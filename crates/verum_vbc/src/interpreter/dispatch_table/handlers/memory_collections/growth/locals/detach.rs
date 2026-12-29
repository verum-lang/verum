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
        heap::ObjectHeader,
        transient::{DetachedSlots, ProofSlots},
    },
    module::VbcModule,
};
use verum_common::{Heap, List};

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
            I::MemExtended { sub_op, operands } if role == Body::Storage => {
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
    phase: Phase,
    pending: Pending,
}

#[derive(Default)]
pub(super) struct Detach {
    proofs: ProofSlots<FunctionId, (), 64>,
    consumers: ProofSlots<(FunctionId, u32, Reg), DetachedSlots, 64>,
    grant: Maybe<Grant>,
    // One independent reservation for a closed entry. Deeper calls keep
    // using the ordinary grant, including all their own cleanup checks.
    // At its final drop the entry must acquire that same ordinary grant.
    entry: Maybe<Heap<Grant>>,
}

impl Detach {
    fn cleanup(&mut self, m: &VbcModule, id: FunctionId) -> Maybe<()> {
        let index = self.proofs.slot(id.0, id, || prove_cleanup(m, id))?;
        self.proofs.selected(index).map(|_| ())
    }

    pub(super) fn cancel(&mut self) {
        self.grant = None;
        self.entry = None;
    }

    pub(super) fn cancel_frame(&mut self, depth: usize) {
        self.grant = None;
        if depth == 1 {
            self.entry = None;
        }
    }

    pub(super) fn departing(&self, depth: usize) -> bool {
        self.grant.as_ref().is_some_and(|g| g.depth == depth) || depth == 1 && self.entry.is_some()
    }

    pub(super) fn begin(&mut self, depth: usize, plain: bool) {
        if depth == 1
            && let Some(entry) = &mut self.entry
        {
            if entry.phase != Phase::Caller || entry.pending != Pending::None {
                self.entry = None;
            } else {
                entry.pending = Pending::Declared;
            }
        }
        if let Some(g) = &mut self.grant {
            if g.phase == Phase::Caller && depth != g.depth {
                return;
            }
            if g.pending != Pending::None || (g.phase == Phase::Caller && !plain) {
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
        if self
            .entry
            .as_ref()
            .is_some_and(|g| g.pending != Pending::None)
        {
            self.entry = None;
        }
        if self
            .grant
            .as_ref()
            .is_some_and(|g| g.pending != Pending::None)
        {
            self.grant = None;
        }
    }
}

impl Grant {
    fn intact(&self, state: &InterpreterState) -> Maybe<Object> {
        let data = self.pointer.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
        let buf = self.buffer.live(state, data, self.capacity)?;
        let range = self.buffer.address..=data.addr().checked_add(buf.data_slice().len())?;
        if state.heap.has_projections(self.buffer.address)
            || state.heap.has_projections(self.owner.address)
            || state.cbgr_mutable_ptrs.iter().any(|p| range.contains(p))
            || state
                .cbgr_ref_creation_epoch
                .keys()
                .any(|p| range.contains(p))
            || state.cbgr_bridge_extents.contains_key(&data.addr())
        {
            return None;
        }
        Some(buf)
    }

    fn header(&self, state: &InterpreterState, v: Value, count: usize) -> Maybe<()> {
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
        self.intact(state)?;
        Some(())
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
        let slots = *cache.selected(index)?.1;
        if slots.requires_entry
            && (state.call_stack.depth() != 2
                || p.reg_base != 0
                || state.transient.local_lists.text_origin() != Some(p.function)
                || state.transient.local_lists.detach.entry.is_some()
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
            phase: Phase::Caller,
            pending: Pending::None,
        };
        grant.header(state, result, count)?;
        if slots.requires_entry {
            state.transient.local_lists.detach.entry = Some(Heap::new(grant));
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
        let Some(g) = state.transient.local_lists.detach.entry.as_ref() else {
            return;
        };
        if state.call_stack.depth() != 1 {
            return;
        }
        let slot = v.cbgr_regref_abs();
        // The compressed sentinel can also be a live slot generation.
        // Never grant an exemption: compare the full current generation.
        let generation = v.cbgr_regref_generation();
        if g.phase != Phase::Caller
            || g.pending != Pending::None
            || !eligible(state, g.caller)
            || !v.is_cbgr_regref()
            || v.cbgr_regref_is_mut()
            || !state.call_stack.current().is_some_and(|f| {
                f.function == g.caller && f.reg_base == 0 && slot < u32::from(f.reg_count)
            })
            || slot as usize >= state.registers.top()
            || g.slots.contains(Reg(slot as u16))
            || state.registers.get_generation(slot) != generation
        {
            state.transient.local_lists.detach.entry = None;
        }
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
        }
        if depth == 1
            && let Some(g) = &mut self.detach.entry
            && g.pending == Pending::Declared
            && !g.slots.contains(receiver)
            && g.slots.disjoint(args)
        {
            g.pending = Pending::Entry(receiver, args);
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
        let Some(g) = state.transient.local_lists.detach.entry.as_ref() else {
            return;
        };
        let Pending::Entry(receiver, expected) = g.pending else {
            return;
        };
        if state.call_stack.depth() != 1
            || g.phase != Phase::Caller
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
            }) || abs as usize >= state.registers.top()
                || g.slots.contains(Reg(abs as u16))
                || state.registers.get_generation(abs) != raw.cbgr_regref_generation()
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
        if let Some(g) = &mut state.transient.local_lists.detach.entry {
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
    }

    pub(in crate::interpreter) fn selected_detach(
        state: &mut InterpreterState,
        id: FunctionId,
        receiver_reg: Reg,
        receiver: Value,
        args: RegRange,
        mutable: bool,
    ) {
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
            Self::selected_append_operands(state, receiver, args, args.count);
        }
        if state.call_stack.depth() == 1
            && let Some(g) = state.transient.local_lists.detach.entry.as_ref()
            && g.pending == Pending::Entry(receiver_reg, args)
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
        if state.call_stack.depth() == 1
            && let Some(mut entry) = state.transient.local_lists.detach.entry.take()
        {
            let Some(frame) = state.call_stack.current() else {
                return;
            };
            let DropPlan::Glue { function, .. } = plan else {
                return;
            };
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
                    && state.call_stack.current_receiver_may_be_borrowed(Reg(i)))
            {
                return;
            }
            if entry.slots.contains(src) {
                if entry.slots.witnessed_unary.is_none()
                    && state.transient.local_lists.detach.grant.is_none()
                {
                    state.transient.local_lists.detach.grant = Some(*entry);
                }
            } else if value.is_regular_ptr()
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
                    .header(state, state.get_reg(entry.output), entry.count)
                    .is_some()
            {
                // Like a disjoint direct call, typed glue gets exactly one
                // operand, the checked sibling. The closed caller cannot have
                // exported any of the protected slots. Suspend its reservation
                // only for this call. No destructor acquires cleanup authority
                // here: the owner's own glue must still pass prove_cleanup,
                // recheck both allocations and detach its backing on return.
                entry.phase = Phase::Sibling;
                state.transient.local_lists.detach.entry = Some(entry);
            }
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
            && g.header(state, value, g.count).is_some()
            && matches!(plan.list_element(&state.module), Ok(Some(_)))
            && state
                .transient
                .local_lists
                .detach
                .cleanup(&state.module, *function)
                .is_some()
        {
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
        if let Some(g) = &mut self.detach.entry {
            if g.phase == Phase::Suspended && origin == Some(g.caller) {
                g.phase = Phase::Caller;
            } else {
                self.detach.entry = None;
            }
        }
    }

    pub(in crate::interpreter) fn boundary(&mut self, entering: Maybe<usize>) {
        let append = self
            .append
            .entry
            .take()
            .and_then(|mut e| e.boundary(entering).then_some(e));
        let entry = self.detach.entry.take().and_then(|mut g| {
            if g.pending != Pending::None {
                return None;
            }
            g.phase = match (entering, g.phase) {
                (Some(1), Phase::Sibling) => Phase::Suspended,
                // The closed entry has already handed off disjoint
                // operands. Its callee dispatches a nested frame. The
                // caller's generation and receiver history must still
                // pass arm_detach before any storage can be released.
                (Some(depth), Phase::Caller) if depth > 1 => Phase::Suspended,
                (None, Phase::Suspended) => Phase::Suspended,
                _ => return None,
            };
            Some(g)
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
        self.detach.entry = entry;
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
            && g.header(state, owner, 0).is_some()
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
        }
    }
}
