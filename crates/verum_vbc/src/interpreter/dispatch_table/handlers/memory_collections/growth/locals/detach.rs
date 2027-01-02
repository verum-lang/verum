//! A fresh append result may be consumed by an owning typed drop. Neither
//! List's layout nor the success of its destructor is proof of uniqueness.
//! Track the two issued allocations through a closed caller and validate
//! each selected method before allowing the actual resize to detach them.
use super::{
    Allocation, FunctionId, InterpreterState, Locals, Maybe, OBJECT_HEADER_SIZE, Object, Reg,
    Value, eligible, slot_generation,
};
use crate::{
    bytecode::decode_instruction,
    drop_plan::DropPlan,
    encoding::decode_reg,
    instruction::{Instruction as I, MemSubOpcode, RegRange},
    interpreter::{
        dispatch_table::handlers::ReaderSlots,
        heap::ObjectHeader,
        transient::{DetachedSlots, ProofSlots},
    },
    module::VbcModule,
};
use verum_common::List;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum Body {
    Destructor,
    Storage,
}

fn aliases(mask: u64, r: Reg) -> bool {
    r.0 >= 64 || mask & (1u64 << r.0) != 0
}

fn disjoint(mask: u64, args: RegRange) -> bool {
    (0..u16::from(args.count)).all(|i| {
        args.start
            .0
            .checked_add(i)
            .is_some_and(|r| !aliases(mask, Reg(r)))
    })
}

// The leaf consumes exactly (destination, owner, index or capacity).
// A sub-opcode by itself says nothing about which storage it accessed.
fn storage_operands(bytes: &[u8], width: u16, mask: u64) -> Maybe<()> {
    let mut cursor = 0;
    let dst = decode_reg(bytes, &mut cursor).ok()?;
    let owner = decode_reg(bytes, &mut cursor).ok()?;
    let argument = decode_reg(bytes, &mut cursor).ok()?;
    (cursor == bytes.len()
        && [dst, owner, argument].iter().all(|reg| reg.0 < width)
        && aliases(mask, owner)
        && !aliases(mask, dst)
        && !aliases(mask, argument))
    .then_some(())
}

#[cfg(test)]
#[path = "../../../../../../../tests/interpreter/detached_storage_operands.rs"]
mod tests;

// Conservative may-alias closure, with no kills. A join can only add a
// possible owner. No operation may address these slots, read raw storage,
// or forward the owner except down another checked method / storage edge.
// Storage bodies cannot call through to another leaf. Collect distinct
// targets before visiting any of them, without recursive proof calls.
fn prove_cleanup(m: &VbcModule, id: FunctionId) -> Maybe<()> {
    let mut pending = List::new();
    check_cleanup(m, id, Body::Destructor, &mut pending)?;
    pending.sort_unstable_by_key(|id| id.0);
    pending.dedup();
    while let Some(leaf) = pending.pop() {
        check_cleanup(m, leaf, Body::Storage, &mut pending)?;
    }
    Some(())
}

fn check_cleanup(
    m: &VbcModule,
    id: FunctionId,
    role: Body,
    pending: &mut List<FunctionId>,
) -> Maybe<()> {
    let f = m.get_function(id)?;
    let width = f.register_count;
    if f.id != id
        || width > 64
        || width == 0
        || !(1..=4096).contains(&f.bytecode_length)
        || f.closure_capture_count.is_some()
        || f.is_generator
        || !f.contexts.is_empty()
    {
        return None;
    }
    let off = f.bytecode_offset as usize;
    let wire = m
        .bytecode
        .get(off..off.checked_add(f.bytecode_length as usize)?)?;
    let mut mask = 1u64; // the destructor receiver is always r0
    for _ in 0..=width {
        let before = mask;
        let mut pc = 0;
        while pc < wire.len() {
            if let I::Mov { src, dst } = decode_instruction(wire, &mut pc).ok()?
                && aliases(mask, src)
            {
                if dst.0 >= width || (dst.0 as usize) < f.params.len() {
                    return None;
                }
                mask |= 1u64 << dst.0;
            }
        }
        if mask == before {
            break;
        }
    }
    let other = |r| !aliases(mask, r);
    let mut pc = 0;
    while pc < wire.len() {
        let instr = decode_instruction(wire, &mut pc).ok()?;
        let valid = match instr {
            I::Mov { dst, src } => aliases(mask, dst) == aliases(mask, src),
            I::Nop
            | I::RetV
            | I::TryBegin { .. }
            | I::TryEnd
            | I::RethrowException
            | I::SetCallWitness { .. } => true,
            I::Ret { value } => other(value),
            I::LoadK { dst, .. }
            | I::LoadI { dst, .. }
            | I::LoadUnit { dst }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst } => other(dst),
            I::DropTyped { src, .. } => other(src),
            I::CmpI { dst, a, b, .. } | I::BinaryI { dst, a, b, .. } => {
                other(dst) && other(a) && other(b)
            }
            I::Not { dst, src } => other(dst) && other(src),
            I::TypeInspect {
                dst,
                query: crate::instruction::TypeInspection::NeedsDrop,
                ..
            } => other(dst),
            I::GetF {
                obj,
                field_idx: 0,
                dst,
            } => role == Body::Destructor && obj == Reg(0) && other(dst),
            I::SetF {
                obj,
                field_idx: 0,
                value,
            } => role == Body::Destructor && obj == Reg(0) && other(value),
            I::Jmp { offset } => (pc as i64 + i64::from(offset)) >= 0,
            I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                other(cond) && (pc as i64 + i64::from(offset)) >= 0
            }
            I::CallM {
                dst,
                receiver,
                args,
                ..
            } => role != Body::Storage && other(dst) && disjoint(mask, args) && receiver == Reg(0),
            I::Call { dst, args, .. } => {
                role == Body::Destructor && other(dst) && disjoint(mask, args)
            }
            I::CallG {
                dst, func_id, args, ..
            } if role == Body::Destructor
                && args.count == 2
                && aliases(mask, args.start)
                && args.start.0.checked_add(1).is_some_and(|r| other(Reg(r)))
                && other(dst) =>
            {
                let target = m.resolve_band_id(func_id).unwrap_or(FunctionId(func_id));
                let callee = m.get_function(target)?;
                if callee.params.len() != 2
                    || callee.requires_intrinsic_implementation()
                    || crate::interpreter::dispatch_table::handlers::wrapper_name_matches(
                        m.strings.get(callee.name)?,
                    )
                {
                    return None;
                }
                pending.push(target);
                true
            }
            I::MemExtended { sub_op, operands } => {
                matches!(
                    MemSubOpcode::from_byte(sub_op),
                    Some(MemSubOpcode::ListStorageRead | MemSubOpcode::ListStorageResize)
                ) && storage_operands(&operands, width, mask).is_some()
            }
            _ => false,
        };
        if !valid {
            return None;
        }
    }
    Some(())
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Caller,
    Sibling,
    Suspended,
    Armed,
    Running,
    Detached,
    Completed,
}

#[derive(Clone, Copy, PartialEq)]
enum Pending {
    None,
    Declared,
    DeclaredOrNumeric,
    Direct,
    Entry(Reg, RegRange),
}

struct Grant {
    depth: usize,
    base: u32,
    caller: FunctionId,
    output: Reg,
    generation: (u32, u16),
    slots: DetachedSlots,
    owner: Allocation,
    buffer: Allocation,
    capacity: usize,
    count: usize,
    pointer: Value,
    // Present only after the checked last reader. Shared projections are
    // allowed up to resize, never across completed owner retirement.
    exports: Maybe<u64>,
    phase: Phase,
    pending: Pending,
    // A disjoint scalar reader can suspend its own proof across this
    // particular cleanup. Losing the grant loses the loan as well.
    loan: Maybe<super::byte_views::Window>,
    // An owner lent to a direct reader requires a live byte-view proof
    // from this exact publication until the matching typed cleanup.
    publication: Maybe<u32>,
    // A fresh split has two slots. Only the binding's normal continuation
    // may consume it. Mov copies the value without changing either generation.
    split_drop: Maybe<(Reg, u32, (u32, u16))>,
}

pub(super) struct LastBuffer {
    pub caller: FunctionId,
    pub output: Reg,
    pub generation: (u32, u16),
    pub slots: DetachedSlots,
    pub owner: Allocation,
    pub buffer: Allocation,
    pub capacity: usize,
    pub count: usize,
    pub exports: Maybe<u64>,
}

impl LastBuffer {
    fn transfer(self, state: &InterpreterState, value: Value) -> Maybe<Grant> {
        let head = self.owner.live(
            state,
            value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3,
        )?;
        let pointer = Value::from_bits(u64::from_ne_bytes(
            head.data_slice()[16..24].try_into().ok()?,
        ));
        self.bind(pointer)
    }

    #[inline]
    fn bind(self, pointer: Value) -> Maybe<Grant> {
        if !pointer.is_regular_ptr() || pointer.as_ptr::<u8>().addr() != self.buffer.address {
            return None;
        }
        Some(Grant {
            depth: 1,
            base: 0,
            caller: self.caller,
            output: self.output,
            generation: self.generation,
            slots: self.slots,
            owner: self.owner,
            buffer: self.buffer,
            capacity: self.capacity,
            count: self.count,
            pointer,
            exports: self.exports,
            phase: Phase::Caller,
            pending: Pending::None,
            loan: None,
            publication: None,
            split_drop: None,
        })
    }
}

#[derive(Default)]
pub(super) struct Detach {
    proofs: ProofSlots<FunctionId, (), 64>,
    sequences: ProofSlots<(FunctionId, Reg, u32), (DetachedSlots, Reg, u32), 64>,
    consumers: ProofSlots<(FunctionId, u32, Reg), DetachedSlots, 64>,
    grant: Maybe<Grant>,
    // The sealed caller may own several independent lists at once.
    // A slot belongs to at most one owner, so this ledger is bounded by
    // the caller register file. Only one destructor can be active.
    entries: List<Grant>,
}

impl Detach {
    fn reserve(&mut self, grant: Grant) -> Maybe<()> {
        if !grant.slots.contains(grant.output)
            || self.entries.iter().any(|other| {
                other.caller != grant.caller
                    || other.base != grant.base
                    || other.phase != Phase::Caller
                    || other.pending != Pending::None
                    || other.slots.intersects(&grant.slots)
                    || [other.owner.address, other.buffer.address]
                        .iter()
                        .any(|&p| p == grant.owner.address || p == grant.buffer.address)
            })
        {
            return None;
        }
        self.entries.push(grant);
        Some(())
    }

    fn cleanup(&mut self, m: &VbcModule, id: FunctionId) -> Maybe<()> {
        let index = self.proofs.slot(id.0, id, || prove_cleanup(m, id))?;
        self.proofs.selected(index).map(|_| ())
    }

    pub(super) fn cancel(&mut self) {
        self.grant = None;
        self.entries.clear();
    }

    pub(super) fn cancel_frame(&mut self, depth: usize) {
        self.grant = None;
        if depth == 1 {
            self.entries.clear();
        }
    }

    pub(super) fn departing(&self, depth: usize) -> bool {
        self.grant.as_ref().is_some_and(|g| g.depth == depth)
            || depth == 1 && !self.entries.is_empty()
    }

    // Sealed entries and closed readers require confirmation of the
    // selected frame on both hits and misses. Other grants end on a miss.
    pub(super) fn begin_direct(&mut self, depth: usize, cached: bool) {
        if let Some(g) = &mut self.grant
            && g.publication.is_some()
            && g.depth == depth
            && g.phase == Phase::Caller
        {
            if g.pending == Pending::None {
                g.pending = Pending::Direct;
            } else {
                self.grant = None;
            }
        } else if !cached {
            self.grant = None;
        }
        self.suspend_entries(depth, Pending::Direct);
    }

    pub(super) fn confirm_direct(
        &mut self,
        depth: usize,
        selected: bool,
        views: &super::byte_views::Views,
    ) {
        // selected_reader already revoked the loan on any difference in
        // callee, argument range, result slot or continuation.
        if let Some(g) = &mut self.grant
            && let Some(pc) = g.publication
            && g.depth == depth
            && g.phase == Phase::Caller
        {
            if g.pending == Pending::Direct
                && selected
                && views.issued_table(depth, g.caller, pc, g.output).is_some()
            {
                g.pending = Pending::None;
            } else {
                self.grant = None;
            }
        }
        if depth != 1 {
            return;
        }
        self.entries.retain_mut(|entry| {
            if !selected || entry.pending != Pending::Direct {
                return false;
            }
            entry.pending = Pending::None;
            true
        });
    }

    fn suspend_entries(&mut self, depth: usize, pending: Pending) {
        if depth == 1 {
            self.entries.retain_mut(|entry| {
                if entry.phase != Phase::Caller || entry.pending != Pending::None {
                    return false;
                }
                entry.pending = pending;
                true
            });
        }
    }

    pub(super) fn begin(&mut self, depth: usize, plain: bool) {
        self.suspend_entries(depth, Pending::Declared);
        if let Some(g) = &mut self.grant {
            if g.phase == Phase::Caller && depth != g.depth {
                return;
            }
            if g.pending != Pending::None
                || (g.phase == Phase::Caller && (!plain || g.publication.is_some()))
            {
                self.cancel();
            } else {
                g.pending = if g.phase == Phase::Caller && !g.slots.has_plain_arguments {
                    Pending::DeclaredOrNumeric
                } else {
                    Pending::Declared
                };
            }
        }
    }

    // Dynamic forwarding can reach a number through a different place.
    // Only an actual declared frame can still prove its receiver.
    pub(super) fn end_numeric(&mut self) {
        if let Some(g) = &mut self.grant
            && g.pending == Pending::DeclaredOrNumeric
        {
            g.pending = Pending::Declared;
        }
    }

    // The selected numeric operation reads its declared operands only.
    // This can discharge a protected caller, never the destructor itself.
    pub(super) fn selected_numeric(&mut self, depth: usize) {
        if let Some(g) = &mut self.grant
            && g.pending == Pending::DeclaredOrNumeric
            && g.depth == depth
        {
            g.pending = Pending::None;
        }
    }

    pub(super) fn end(&mut self) {
        self.entries.retain(|g| g.pending == Pending::None);
        if self
            .grant
            .as_ref()
            .is_some_and(|g| g.pending != Pending::None)
        {
            self.grant = None;
        }
    }
}

impl Locals {
    /// Only for a linked group of identical shared register loans and
    /// selected positional, read-only bodies. Check the live entry before
    /// invocation, before any begin_direct. Never resume a suspended grant,
    /// confirm a missing frame, or create permission to release storage.
    pub(in crate::interpreter) fn permits_reader_group(
        state: &InterpreterState,
        caller: FunctionId,
        receiver: Reg,
        writes: &ReaderSlots,
        reference: Value,
    ) -> bool {
        let locals = &state.transient.local_lists;
        let Some(frame) = state.call_stack.current() else {
            return false;
        };
        if state.call_stack.depth() != 1
            || frame.function != caller
            || frame.reg_base != 0
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || usize::from(frame.reg_count) != state.registers.top()
            || receiver.0 >= frame.reg_count
            || !eligible(state, caller)
            || locals.text_origin() != Some(caller)
            || locals.append.depth != 0
            || locals.check_append_frame(1)
            || locals.text.departing(1)
            || locals.views.departing(1)
            || locals.departing(2)
            || locals.has_value_handoff()
            || state.cbgr_deref_source.is_some_and(|(src, _)| src == receiver.0)
            || !reference.is_cbgr_regref()
            || reference.cbgr_regref_is_mut()
            || reference.cbgr_regref_abs() != u32::from(receiver.0)
            || !super::current_operand(state, reference)
        {
            return false;
        }
        let value = state.get_reg(receiver);
        if !value.is_regular_ptr() || value.is_nil() {
            return false;
        }
        let address = value.as_ptr::<u8>().addr();
        locals.detach.permits_group_slots(caller, receiver, writes, frame.reg_count, |g| {
            let owner = state.get_reg(g.output);
            address != g.owner.address
                && address != g.buffer.address
                && owner.is_regular_ptr()
                && owner.as_ptr::<u8>().addr() == g.owner.address
                && slot_generation(state, 0, g.output) == Some(g.generation)
        })
    }
}

impl Detach {
    // The linker records every destination, including overwritten temporaries.
    // All arguments are earlier writes in that same group. Only the receiver
    // is a live input. Every outstanding entry must allow the entire group.
    fn permits_group_slots(
        &self,
        caller: FunctionId,
        receiver: Reg,
        writes: &ReaderSlots,
        width: u16,
        current: impl Fn(&Grant) -> bool,
    ) -> bool {
        let Some(words) = writes.words_for(receiver, width) else {
            return false;
        };
        self.grant.is_none()
            && !self.entries.is_empty()
            && self.entries.iter().all(|g| {
                g.depth == 1
                    && g.base == 0
                    && g.caller == caller
                    && g.phase == Phase::Caller
                    && g.pending == Pending::None
                    && g.publication.is_none()
                    && g.loan.is_none()
                    && g.exports.is_none()
                    && g.split_drop.is_none()
                    && g.slots.requires_entry
                    && g.slots.constructor.is_none()
                    && g.slots.witnessed_unary.is_none()
                    && g.output.0 < width
                    && g.slots.contains(g.output)
                    && !g.slots.intersects_prefix(words)
                    && current(g)
            })
    }
}

impl Grant {
    fn intact(&self, state: &InterpreterState) -> Maybe<Object> {
        let data = self.pointer.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
        let buf = self.buffer.live(state, data, self.capacity)?;
        self.check_access(state, &buf)?;
        Some(buf)
    }

    // The backing has already passed exact allocation and exclusivity checks
    // in this immutable inspection. Revalidate after any guest operation.
    fn check_access(&self, state: &InterpreterState, buf: &Object) -> Maybe<()> {
        let data = buf.data_ptr();
        if self.split_drop.is_some()
            && (!buf.header().flags.contains(crate::interpreter::heap::ObjectFlags::HAS_REFS)
                || state.heap.has_projections(self.owner.address))
        {
            return None;
        }
        let range = self.buffer.address..=data.addr().checked_add(buf.data_slice().len())?;
        let revocable = if let Some(exports) = self.exports {
            if state.heap.projection_export_stamp()? != exports {
                return None;
            }
            matches!(self.phase, Phase::Caller | Phase::Running)
                && state
                    .heap
                    .only_shared_sequence_views(self.owner.address, self.buffer.address)
        } else {
            false
        };
        if state.heap.has_projections(self.buffer.address)
            || !revocable && state.heap.has_projections(self.owner.address)
            || state.cbgr_mutable_ptrs.iter().any(|p| range.contains(p))
            || state
                .cbgr_ref_creation_epoch
                .keys()
                .any(|p| range.contains(p))
            || state.cbgr_bridge_extents.contains_key(&data.addr())
        {
            return None;
        }
        Some(())
    }

    fn checked_buffer(&self, state: &InterpreterState, v: Value, count: usize) -> Maybe<Object> {
        if !v.is_regular_ptr() || v.as_ptr::<u8>().addr() != self.owner.address {
            return None;
        }
        let head = self
            .owner
            .live(state, v.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE), 3)?;
        let mut words = head.data_slice().chunks_exact(8);
        let mut next = || {
            Some(Value::from_bits(u64::from_ne_bytes(
                words.next()?.try_into().ok()?,
            )))
        };
        if next()?.try_as_i64()? != count as i64
            || next()?.try_as_i64()? != self.capacity as i64
            || next()?.to_bits() != self.pointer.to_bits()
        {
            return None;
        }
        self.intact(state)
    }
}

impl Locals {
    pub(super) fn receive_builder(
        state: &mut InterpreterState,
        result: Value,
        owner: Allocation,
        buffer: Allocation,
        count: usize,
        capacity: usize,
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let p = state.call_stack.parent()?;
        let root = frame.return_reg;
        if !eligible(state, p.function)
            || !eligible(state, frame.function)
            || p.pc != frame.return_pc
            || !p.parameter_convention_checked
            || p.operand_end != u32::MAX
            || frame.caller_base != p.reg_base
            || p.reg_count != state.module.get_function(p.function)?.register_count
            || p.reg_base.checked_add(u32::from(p.reg_count))? != frame.reg_base
            || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize
                != state.registers.top()
            || state.registers.top() > DetachedSlots::LIMIT
            || state.pending_call_witness.is_some()
            || state.pending_deref_receiver.is_some()
            || owner.address == buffer.address
            || capacity == 0
            || state.transient.local_lists.detach.grant.is_some()
        {
            return None;
        }
        let cache = &mut state.transient.local_lists.detach.consumers;
        let key = (p.function, p.pc, root);
        let index = cache.slot(p.function.0 ^ p.pc.rotate_left(5), key, || {
            DetachedSlots::prove(&state.module, p.function, p.pc, root)
        })?;
        let (slots, publication) = if let Some((_, slots)) = cache.selected(index) {
            (*slots, None)
        } else {
            // Ref can reborrow through an earlier data dereference instead
            // of referring to the table slot. The closed reader proves only
            // slot loans. No new Deref is admitted after this publication.
            if state.cbgr_deref_source.is_some() {
                return None;
            }
            // Never cache a permission that depends on a particular loan.
            let depth = state.call_stack.depth().checked_sub(1)?;
            let mask = state
                .transient
                .local_lists
                .views
                .issued_table(depth, p.function, p.pc, root)?;
            (DetachedSlots::from_table(mask, root)?, Some(p.pc))
        };
        if slots.requires_entry
            && (state.call_stack.depth() != 2
                || p.reg_base != 0
                || state.transient.local_lists.text_origin() != Some(p.function)
                || !state.transient.local_lists.detach.entries.is_empty()
                || state.current_exception.is_some())
        {
            return None;
        }
        if (0..p.reg_count).any(|i| slots.contains(Reg(i)) && p.receiver_may_be_borrowed(Reg(i)))
            || (0..state.registers.top() as u32).any(|i| {
                let v = state.registers.get_absolute(i);
                v.is_cbgr_regref()
                    && v.cbgr_regref_abs() >= p.reg_base
                    && v.cbgr_regref_abs() < frame.reg_base
                    && slots.contains(Reg((v.cbgr_regref_abs() - p.reg_base) as u16))
            })
        {
            return None;
        }
        let head = owner.live(
            state,
            result.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3,
        )?;
        let pointer = Value::from_bits(u64::from_ne_bytes(
            head.data_slice()[16..24].try_into().ok()?,
        ));
        if !pointer.is_regular_ptr() || pointer.as_ptr::<u8>().addr() != buffer.address {
            return None;
        }
        let grant = Grant {
            depth: state.call_stack.depth() - 1,
            base: p.reg_base,
            caller: p.function,
            output: root,
            generation: slot_generation(state, p.reg_base, root)?,
            slots,
            owner,
            buffer,
            capacity,
            count,
            pointer,
            exports: None,
            phase: Phase::Caller,
            pending: Pending::None,
            loan: None,
            publication,
            split_drop: None,
        };
        grant.checked_buffer(state, result, count)?;
        if slots.requires_entry {
            state.transient.local_lists.detach.reserve(grant)?;
        } else {
            state.transient.local_lists.detach.grant = Some(grant);
        }
        Some(())
    }

    pub(in crate::interpreter) fn cancel_detach(&mut self) {
        self.detach.cancel();
        self.append.entry = None;
    }

    // Wire checks describe the register holding the reference, not
    // the physical slot read through it. Admit only immutable direct
    // register references into the same sealed entry, even if ordinary
    // CBGR diagnostics are disabled. Never replace the actual check.
    #[inline]
    pub(in crate::interpreter) fn observe_detach_address(state: &mut InterpreterState, v: Value) {
        Self::observe_entry_address(state, v);
        if state.call_stack.depth() != 1 || state.transient.local_lists.detach.entries.is_empty() {
            return;
        }
        let slot = v.cbgr_regref_abs();
        let mut entries = std::mem::take(&mut state.transient.local_lists.detach.entries);
        entries.retain(|g| {
            !(g.phase != Phase::Caller
                || g.pending != Pending::None
                || !eligible(state, g.caller)
                || !v.is_cbgr_regref()
                || v.cbgr_regref_is_mut()
                || !state.call_stack.current().is_some_and(|f| {
                    f.function == g.caller && f.reg_base == 0 && slot < u32::from(f.reg_count)
                })
                || g.slots.contains(Reg(slot as u16))
                || !super::current_operand(state, v))
        });
        state.transient.local_lists.detach.entries = entries;
    }

    // Preserve the original register and range until the actual dispatch
    // branch discharges them. In particular a forwarded receiver or an
    // intercepted call with a rewritten argument list is not evidence.
    pub(in crate::interpreter) fn issuing_detach(
        &mut self,
        depth: usize,
        receiver: Reg,
        args: RegRange,
    ) {
        if depth == 1
            && let Some(e) = &mut self.append.entry
        {
            e.issue(receiver, args);
        } else if depth == 2 {
            self.issue_reader_call(receiver, args);
        }
        if depth == 1 {
            for g in &mut self.detach.entries {
                if g.pending == Pending::Declared
                    && !g.slots.contains(receiver)
                    && g.slots.disjoint(args)
                {
                    g.pending = Pending::Entry(receiver, args);
                }
            }
        }
    }

    // Discharge only the operation actually executed, after its argument
    // reads. The selected branch supplies its exact arity. In particular
    // an empty formal range cannot authorize a hidden first argument.
    pub(in crate::interpreter) fn selected_detach_operands(
        state: &mut InterpreterState,
        actual: Value,
        args: RegRange,
        arity: u8,
    ) {
        Self::selected_append_operands(state, actual, args, arity);
        if state.call_stack.depth() != 1 || state.transient.local_lists.detach.entries.is_empty() {
            return;
        }
        let mut entries = std::mem::take(&mut state.transient.local_lists.detach.entries);
        for g in &mut entries {
            Self::discharge(state, g, actual, args, arity);
        }
        state.transient.local_lists.detach.entries = entries;
    }

    fn discharge(
        state: &InterpreterState,
        g: &mut Grant,
        actual: Value,
        args: RegRange,
        arity: u8,
    ) {
        let Pending::Entry(receiver, expected) = g.pending else {
            return;
        };
        if g.phase != Phase::Caller
            || !eligible(state, g.caller)
            || expected != args
            || args.count != arity
        {
            return;
        }
        let raw = state.get_reg(receiver);
        if raw.is_cbgr_regref() {
            let abs = raw.cbgr_regref_abs();
            if !state.call_stack.current().is_some_and(|f| {
                f.function == g.caller && f.reg_base == 0 && abs < u32::from(f.reg_count)
            }) || g.slots.contains(Reg(abs as u16))
                || !super::current_operand(state, raw)
                // A declared method receives the original register reference.
                // A primitive may already have loaded the very same slot.
                || (raw.to_bits() != actual.to_bits()
                    && state.registers.get_absolute(abs).to_bits() != actual.to_bits())
            {
                return;
            }
        } else if raw.to_bits() != actual.to_bits() {
            return;
        }
        if arity == 0
            && let Some(resume) = g.slots.witnessed_unary
            && state.call_stack.current().is_some_and(|f| {
                f.function == g.caller && f.reg_base == g.base && f.pc == u32::from(resume)
            })
        {
            g.slots.witnessed_unary = None;
        }
        g.pending = Pending::None;
    }

    pub(in crate::interpreter) fn selected_detach(
        state: &mut InterpreterState,
        id: FunctionId,
        receiver_reg: Reg,
        receiver: Value,
        args: RegRange,
        mutable: bool,
    ) {
        if state.call_stack.depth() == 2 && state.transient.local_lists.observing_buffer() {
            Self::selected_reader_call(state, id, receiver_reg, receiver, args);
        }
        if state.call_stack.depth() == 1
            && state.transient.local_lists.append.entry.is_some()
            && state.get_reg(receiver_reg).to_bits() == receiver.to_bits()
            && state.module.get_function(id).is_some_and(|f| {
                f.id == id
                    && f.params.len() == usize::from(args.count) + 1
                    && !f.is_generator
                    && f.closure_capture_count.is_none()
                    && f.contexts.is_empty()
            })
        {
            if !mutable {
                let _ = Self::observe_last_reader(state, id, receiver_reg, receiver, args);
            }
            Self::selected_append_operands(state, receiver, args, args.count);
        }
        if state.call_stack.depth() == 1
            && state
                .transient
                .local_lists
                .detach
                .entries
                .iter()
                .any(|g| g.pending == Pending::Entry(receiver_reg, args))
            && state.get_reg(receiver_reg).to_bits() == receiver.to_bits()
            && state.module.get_function(id).is_some_and(|f| {
                f.params.len() == usize::from(args.count) + 1
                    && !f.is_generator
                    && f.closure_capture_count.is_none()
                    && f.contexts.is_empty()
            })
        {
            Self::selected_detach_operands(state, receiver, args, args.count);
        }
        let Some(g) = state.transient.local_lists.detach.grant.as_ref() else {
            return;
        };
        if g.pending == Pending::None {
            return;
        }
        // An explicit Deref hop or an implicit receiver substitution cannot
        // discharge the original operand proof. The actual selected frame
        // must consume exactly the closed range checked on the wire.
        let same = state.get_reg(receiver_reg).to_bits() == receiver.to_bits();
        let admitted = if g.phase == Phase::Caller {
            state.call_stack.depth() == g.depth
                && !g.slots.contains(receiver_reg)
                && g.slots.disjoint(args)
        } else {
            mutable
                && receiver_reg == Reg(0)
                && state
                    .module
                    .get_function(id)
                    .is_some_and(|f| f.params.len() == usize::from(args.count) + 1)
                && state
                    .transient
                    .local_lists
                    .detach
                    .cleanup(&state.module, id)
                    .is_some()
        };
        let ledger = &mut state.transient.local_lists.detach;
        if !same || !admitted {
            ledger.cancel();
        } else if let Some(g) = ledger.grant.as_mut() {
            g.pending = Pending::None;
        }
    }

    pub(in crate::interpreter) fn arm_detach(
        state: &mut InterpreterState,
        src: Reg,
        value: Value,
        plan: &DropPlan,
    ) {
        if state.call_stack.depth() == 1 && !state.transient.local_lists.detach.entries.is_empty() {
            let mut entries = std::mem::take(&mut state.transient.local_lists.detach.entries);
            let Some(frame) = state.call_stack.current() else {
                return;
            };
            let DropPlan::Glue { function, .. } = plan else {
                return;
            };
            entries.retain_mut(|entry| {
                if entry.phase != Phase::Caller
                || entry.pending != Pending::None
                || state.current_exception.is_some()
                || frame.function != entry.caller
                || frame.reg_base != 0
                // A nested dispatch clears the entry origin. Only the
                // checked return to the same suspended PC restores it.
                || state.transient.local_lists.text_origin() != Some(entry.caller)
                || !eligible(state, frame.function)
                || (0..frame.reg_count).any(|i| entry.slots.contains(Reg(i))
                    && state.call_stack.current_receiver_may_be_borrowed(Reg(i))
                    && !(entry.slots.constructor == Some(Reg(i))
                        && i < 64
                        && state.transient.local_lists.receivers.by_value & (1 << i) != 0))
                {
                    return false;
                }
                if entry.slots.contains(src) {
                    return entry.slots.witnessed_unary.is_none();
                }
                if value.is_regular_ptr()
                    && value.as_ptr::<u8>().addr() != entry.owner.address
                    && value.as_ptr::<u8>().addr() != entry.buffer.address
                    && eligible(state, *function)
                    && state.module.get_function(*function).is_some_and(|f| {
                        f.id == *function
                            && f.params.len() == 1
                            && f.register_count > 0
                            && f.bytecode_length > 0
                            && !f.requires_intrinsic_implementation()
                            && f.closure_capture_count.is_none()
                            && !f.is_generator
                            && f.contexts.is_empty()
                    })
                    && slot_generation(state, entry.base, entry.output) == Some(entry.generation)
                    && entry
                        .checked_buffer(state, state.get_reg(entry.output), entry.count)
                        .is_some()
                {
                    // Like a disjoint direct call, typed glue gets exactly one
                    // operand, the checked sibling. The closed caller cannot have
                    // exported any of the protected slots. Suspend its reservation
                    // only for this call. No destructor acquires cleanup authority
                    // here: the owner's own glue must still pass prove_cleanup,
                    // recheck both allocations and detach its backing on return.
                    entry.phase = Phase::Sibling;
                    return true;
                }
                false
            });
            if let Some(idx) = entries.iter().position(|e| e.slots.contains(src)) {
                let g = entries.swap_remove(idx);
                if state.transient.local_lists.detach.grant.is_none() {
                    state.transient.local_lists.detach.grant = Some(g);
                }
            }
            state.transient.local_lists.detach.entries = entries;
        }
        if state.call_stack.depth() == 1
            && let Some(last) = Self::take_last_buffer(state, src, value)
            && state.transient.local_lists.detach.grant.is_none()
        {
            state.transient.local_lists.detach.grant = last.transfer(state, value);
        }
        let Some(mut g) = state.transient.local_lists.detach.grant.take() else {
            return;
        };
        let DropPlan::Glue { function, .. } = plan else {
            return;
        };
        let Some(f) = state.call_stack.current() else {
            return;
        };
        if g.phase == Phase::Caller
            && g.pending == Pending::None
            && g.depth == state.call_stack.depth()
            && f.function == g.caller
            && f.reg_base == g.base
            && eligible(state, g.caller)
            && eligible(state, *function)
            && g.slots.contains(src)
            && state.get_reg(g.output).to_bits() == value.to_bits()
            && slot_generation(state, g.base, g.output) == Some(g.generation)
            && g.checked_buffer(state, value, g.count).is_some()
            && let Ok(Some(element)) = plan.list_element(&state.module)
            && g.split_drop.is_none_or(|(binding, resume, generation)| {
                src == binding
                    && f.pc == resume
                    && state.current_exception.is_none()
                    && state.pending_deref_receiver.is_none()
                    && state.pending_call_witness.is_none()
                    && slot_generation(state, g.base, binding) == Some(generation)
                    && matches!(element, crate::TypeRef::Concrete(crate::TypeId::TEXT))
            })
            && state
                .transient
                .local_lists
                .detach
                .cleanup(&state.module, *function)
                .is_some()
        {
            // The reader independently verifies the exact exit, table
            // operand and every successful scalar append. A type annotation
            // alone cannot certify that the cleanup is disjoint.
            let views = &mut state.transient.local_lists.views;
            if let Some(pc) = g.publication
                && views
                    .issued_table(g.depth, g.caller, pc, g.output)
                    .is_none()
            {
                return;
            }
            if matches!(element, crate::TypeRef::Concrete(crate::TypeId::INT))
                && state.current_exception.is_none()
            {
                g.loan = views.take_cleanup(g.depth, g.base, g.caller, f.pc, src);
            }
            if g.publication.is_some() && g.loan.is_none() {
                return;
            }
            g.phase = Phase::Armed;
            state.transient.local_lists.detach.grant = Some(g);
        }
    }

    // Nested execution cannot use the entry reservation. Only the
    // matched normal return may restore it, after verifying the same
    // caller, PC and image. A second boundary invalidates the proof.
    pub(in crate::interpreter) fn finish_entry_boundary(&mut self) {
        let origin = self.text_origin();
        if let Some(e) = &mut self.append.entry
            && !e.resume(origin)
        {
            self.append.entry = None;
        }
        self.detach.entries.retain_mut(|g| {
            if g.phase != Phase::Suspended || origin != Some(g.caller) {
                return false;
            }
            g.phase = Phase::Caller;
            true
        });
    }

    pub(in crate::interpreter) fn boundary(&mut self, entering: Maybe<usize>) {
        let append = self
            .append
            .entry
            .take()
            .and_then(|mut e| e.boundary(entering).then_some(e));
        let mut entries = std::mem::take(&mut self.detach.entries);
        entries.retain_mut(|g| {
            if g.pending != Pending::None {
                return false;
            }
            g.phase = match (entering, g.phase) {
                (Some(1), Phase::Sibling) => Phase::Suspended,
                // The closed entry has already handed off disjoint
                // operands. Its callee dispatches a nested frame. The
                // caller's generation and receiver history must still
                // pass arm_detach before any storage can be released.
                (Some(depth), Phase::Caller) if depth > 1 => Phase::Suspended,
                (None, Phase::Suspended) => Phase::Suspended,
                _ => return false,
            };
            true
        });
        let grant = self.detach.grant.take().and_then(|mut g| {
            g.phase = match (entering, g.phase) {
                (Some(n), Phase::Armed) if n == g.depth => Phase::Running,
                (None, Phase::Detached) => Phase::Completed,
                _ => return None,
            };
            Some(g)
        });
        self.interrupt();
        self.append.entry = append;
        self.detach.grant = grant;
        self.detach.entries = entries;
    }

    pub(in crate::interpreter) fn detaching(
        state: &mut InterpreterState,
        owner: Value,
        data: *mut u8,
        capacity: usize,
        managed_zero: bool,
    ) {
        let Some(mut g) = state.transient.local_lists.detach.grant.take() else {
            return;
        };
        if managed_zero
            && g.phase == Phase::Running
            && g.pending == Pending::None
            && state.call_stack.depth() > g.depth
            && g.capacity == capacity
            && data.addr() == g.buffer.address + OBJECT_HEADER_SIZE
            && g.checked_buffer(state, owner, 0).is_some()
        {
            g.phase = Phase::Detached;
            state.transient.local_lists.detach.grant = Some(g);
        }
    }

    // Validate the committed header again after the last guest operation
    // and immediately before normal retirement consumes it. An empty
    // resize followed by another update is not a completed transfer.
    pub(in crate::interpreter) fn detached_header(state: &InterpreterState, value: Value) -> bool {
        let Some(g) = state.transient.local_lists.detach.grant.as_ref() else {
            return false;
        };
        if g.phase != Phase::Completed || !value.is_regular_ptr() {
            return false;
        }
        let Some(owner) = g.owner.live(
            state,
            value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3,
        ) else {
            return false;
        };
        let mut fields = owner.data_slice().chunks_exact(8);
        let mut next = || {
            fields
                .next()
                .map(|bytes| Value::from_bits(u64::from_ne_bytes(bytes.try_into().unwrap())))
        };
        next().and_then(|v| v.try_as_i64()) == Some(0)
            && next().and_then(|v| v.try_as_i64()) == Some(0)
            && next().is_some_and(|v| {
                v.to_bits() == Value::from_ptr(std::ptr::null_mut::<()>()).to_bits()
            })
    }

    pub(in crate::interpreter) fn complete_detach(
        state: &mut InterpreterState,
        value: Value,
        success: bool,
    ) {
        let Some(g) = state.transient.local_lists.detach.grant.take() else {
            return;
        };
        if success
            && g.phase == Phase::Completed
            && g.pending == Pending::None
            && state.call_stack.depth() == g.depth
            && eligible(state, g.caller)
            && value.is_regular_ptr()
            && value.as_ptr::<u8>().addr() == g.owner.address
            && !state.heap.contains(value.as_ptr::<ObjectHeader>())
            && let Some(dead) = g.intact(state)
        {
            // SAFETY: all observers were confined to the verified frame and
            // selected cleanup chain. The resize cleared the only storage
            // edge, the owner retired, and the backing still has its exact
            // issued identity. The normal destructor handled all elements.
            unsafe {
                state.heap.free(dead);
            }
            if let Some(loan) = g.loan {
                Self::resume_views(state, g.depth, g.base, g.caller, loan);
            }
        }
    }
}

impl Locals {
    /// True if dropping `value` must execute through `DropPlan::Glue` so
    /// active terminal cleanup, scalar byte-view loans, or publication-bound
    /// detach grants run their exact resume protocol.
    #[inline]
    pub(in crate::interpreter) fn detach_requires_glue(
        state: &InterpreterState,
        value: Value,
        is_scalar_elements: bool,
    ) -> bool {
        let locals = &state.transient.local_lists;
        if locals.has_active_cleanup_for(state.call_stack.depth()) {
            return true;
        }
        if is_scalar_elements && locals.views.has_active() {
            return true;
        }
        if !value.is_regular_ptr() {
            return false;
        }
        let addr = value.as_ptr::<u8>().addr();
        if let Some(g) = locals.detach.grant.as_ref()
            && (g.owner.address != addr
                || g.phase != Phase::Caller
                || g.pending != Pending::None
                || g.publication.is_some()
                || g.loan.is_some())
        {
            return true;
        }
        locals.detach.entries.iter().any(|g| {
            g.owner.address == addr
                && (g.phase != Phase::Caller
                    || g.pending != Pending::None
                    || g.publication.is_some()
                    || g.loan.is_some())
        })
    }

    /// Read-only check returning an exclusively releasable push-grown backing
    /// buffer tracked in `local_lists.detach` or `local_lists.append.entry`
    /// (with zero state mutations before element validation completes).
    pub(in crate::interpreter) fn peek_fast_drop_detach_buffer(
        state: &InterpreterState,
        src: Reg,
        value: Value,
        storage_data: *mut u8,
        storage_capacity: usize,
        list_len: usize,
    ) -> Maybe<Object> {
        if state.current_exception.is_some() || !value.is_regular_ptr() {
            return None;
        }
        let frame = state.call_stack.current()?;
        let depth = state.call_stack.depth();
        let owner_addr = value.as_ptr::<u8>().addr();
        let check_grant = |g: &Grant| -> Maybe<Object> {
            if g.phase != Phase::Caller
                || g.pending != Pending::None
                || g.publication.is_some()
                || g.loan.is_some()
                || g.depth != depth
                || g.caller != frame.function
                || g.base != frame.reg_base
                || g.owner.address != owner_addr
                || g.capacity != storage_capacity
                || g.buffer.address.checked_add(OBJECT_HEADER_SIZE)? != storage_data.addr()
                || !g.slots.contains(src)
                || g.slots.witnessed_unary.is_some()
                || !eligible(state, g.caller)
            {
                return None;
            }
            if depth == 1 {
                if frame.reg_base != 0
                    || state.transient.local_lists.text_origin() != Some(g.caller)
                    || (0..frame.reg_count).any(|i| {
                        g.slots.contains(Reg(i))
                            && state.call_stack.current_receiver_may_be_borrowed(Reg(i))
                            && !(g.slots.constructor == Some(Reg(i))
                                && i < 64
                                && state.transient.local_lists.receivers.by_value & (1 << i) != 0)
                    })
                {
                    return None;
                }
            }
            // Both allocations were checked by Allocation::live during
            // this immutable inspection, including plain layout and sole
            // ownership. The backing still needs the UNIT slot receipt.
            let buf = g.checked_buffer(state, value, list_len)?;
            if !buf.header().has_unit_slots()
                || state.source_heap_slots.contains_key(&buf.as_ptr().addr())
            {
                return None;
            }
            Some(buf)
        };
        let detach = &state.transient.local_lists.detach;
        if let Some(g) = detach.grant.as_ref()
            && let Some(buf) = check_grant(g)
        {
            return Some(buf);
        }
        for g in &detach.entries {
            if g.owner.address == owner_addr
                && let Some(buf) = check_grant(g)
            {
                return Some(buf);
            }
        }
        // The fast path above requires a UNIT slot receipt. A local
        // append without a reader always owns a LIST backing, so check
        // its continuation once, in arm_detach on the normal glue path.
        if depth == 1
            && detach.grant.is_none()
            && state.transient.local_lists.observing_buffer()
            && let Some(last) = Self::peek_last_buffer(state, src, value)
            && let Some(g) = last.transfer(state, value)
            && let Some(buf) = check_grant(&g)
        {
            return Some(buf);
        }
        None
    }

    /// Remove any matching non-loan detach or append-entry reservation for a
    /// canonical `List` retired directly without invoking Glue.
    #[inline]
    pub(in crate::interpreter) fn retire_fast_dropped_list(
        state: &mut InterpreterState,
        owner_addr: usize,
    ) {
        let locals = &mut state.transient.local_lists;
        if locals
            .detach
            .grant
            .as_ref()
            .is_some_and(|g| g.owner.address == owner_addr)
        {
            locals.detach.grant = None;
        }
        if !locals.detach.entries.is_empty() {
            locals.detach.entries.retain(|g| g.owner.address != owner_addr);
        }
        locals.clear_append_entry_for_owner(owner_addr);
    }

    pub(in crate::interpreter) fn checked_list_cleanup(
        state: &mut InterpreterState,
        function: FunctionId,
    ) -> Maybe<()> {
        state.transient.local_lists.detach.cleanup(&state.module, function)
    }

    // Called immediately after publishing a fully initialized Text split.
    // Use the same ledger as append results, including actual call selection,
    // suspension across sibling glue and the checked zero-capacity resize.
    pub(in crate::interpreter) fn published_split(
        state: &mut InterpreterState,
        root: Reg,
        value: Value,
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let caller = frame.function;
        if state.call_stack.depth() != 1
            || frame.reg_base != 0
            || !frame.parameter_convention_checked
            || frame.operand_end != frame.pc
            || frame.reg_count as usize != state.registers.top()
            || frame.reg_count as usize > DetachedSlots::LIMIT
            || root.0 >= frame.reg_count
            || !eligible(state, caller)
            || state.transient.local_lists.text_origin() != Some(caller)
            || state.cbgr_deref_source.is_some()
            || state.transient.local_lists.detach.grant.is_some()
            || state.pending_call_witness.is_some()
            || state.pending_deref_receiver.is_some()
            || !value.is_regular_ptr()
            || state.get_reg(root).to_bits() != value.to_bits()
        {
            return None;
        }
        let f = state.module.get_function(caller)?;
        if f.register_count != frame.reg_count || f.id != caller {
            return None;
        }

        let key = (caller, root, frame.pc);
        let cache = &mut state.transient.local_lists.detach.sequences;
        let site = cache.slot(caller.0, key, || {
            DetachedSlots::split(&state.module, caller, key.2, root)
        })?;
        let &(slots, binding, resume) = cache.selected(site)?.1;
        if binding.0 >= frame.reg_count
            || binding == root
            || !slots.contains(binding)
            || !slots.requires_entry
            || slots.constructor.is_some()
            || (0..frame.reg_count).any(|i| {
                let v = state.registers.get_absolute(u32::from(i));
                slots.contains(Reg(i)) && frame.receiver_may_be_borrowed(Reg(i))
                    || v.is_cbgr_regref()
                        && (v.cbgr_regref_abs() >= u32::from(frame.reg_count)
                            || slots.contains(Reg(v.cbgr_regref_abs() as u16)))
            })
        {
            return None;
        }

        let grant = Self::split_grant(state, caller, root, value, slots, binding, resume)?;
        state.transient.local_lists.detach.reserve(grant)
    }

    // Capture both identities in one immutable inspection of the fresh
    // split. There is no prior generation to revalidate until the next
    // use, which still goes through Grant::checked_buffer.
    fn split_grant(
        state: &InterpreterState,
        caller: FunctionId,
        root: Reg,
        value: Value,
        slots: DetachedSlots,
        binding: Reg,
        resume: u32,
    ) -> Maybe<Grant> {
        let owner = Allocation::unique_plain(
            state,
            value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3 * size_of::<Value>(),
        )?;
        if owner.type_id() != crate::TypeId::LIST
            || owner.as_ptr().addr() != value.as_ptr::<u8>().addr()
        {
            return None;
        }
        let mut fields = owner.data_slice().chunks_exact(8);
        let mut next = || {
            Some(Value::from_bits(u64::from_ne_bytes(
                fields.next()?.try_into().ok()?,
            )))
        };
        let count = usize::try_from(next()?.try_as_i64()?).ok()?;
        let capacity = usize::try_from(next()?.try_as_i64()?).ok()?;
        let pointer = next()?;
        if count == 0 || count != capacity || !pointer.is_regular_ptr() {
            return None;
        }
        let backing = Allocation::unique_plain(
            state,
            pointer.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            count.checked_mul(size_of::<Value>())?,
        )?;
        if backing.type_id() != crate::TypeId::UNIT {
            return None;
        }
        let last = LastBuffer {
            caller,
            output: root,
            generation: slot_generation(state, 0, root)?,
            slots,
            owner: Allocation::issued(&owner),
            buffer: Allocation::issued(&backing),
            capacity,
            count,
            exports: Some(state.heap.projection_export_stamp()?),
        };
        let mut g = last.bind(pointer)?;
        g.split_drop = Some((binding, resume, slot_generation(state, 0, binding)?));
        g.check_access(state, &backing)?;
        Some(g)
    }

    pub(super) fn park_buffer(
        state: &mut InterpreterState,
        owner: Value,
        last: LastBuffer,
    ) -> Maybe<()> {
        let g = last.transfer(state, owner)?;
        g.checked_buffer(state, owner, g.count)?;
        state.transient.local_lists.detach.reserve(g)
    }
}
