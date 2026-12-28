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
    instruction::{Instruction as I, MemSubOpcode, RegRange},
    interpreter::{heap::ObjectHeader, transient::ProofSlots},
    module::VbcModule,
};

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum Body {
    Consumer { resume: u32, output: Reg },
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

// Conservative may-alias closure, with no kills. A join can only add a
// possible owner. No operation may address these slots, read raw storage,
// or forward the owner except down another checked method / storage edge.
// Backedges cannot leave the checked region. The storage leaf contains
// no calls, so this traversal uses at most two parser frames.
fn prove(m: &VbcModule, id: FunctionId, role: Body) -> Maybe<u64> {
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
    let (start, root) = match role {
        Body::Consumer { resume, output } => (resume as usize, output),
        _ => (0, Reg(0)),
    };
    if root.0 >= width || (root.0 as usize) < f.params.len() && start != 0 || start >= wire.len() {
        return None;
    }
    let mut mask = 1u64 << root.0;
    for _ in 0..=width {
        let before = mask;
        let mut pc = start;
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
        let at = pc;
        let instr = decode_instruction(wire, &mut pc).ok()?;
        if at < start {
            // A saved reference to a destination would be an implicit input
            // even if no explicit reference is formed after publication.
            match instr {
                I::Ref { src, .. } if other(src) => {}
                I::Mov { .. }
                | I::TryBegin { .. }
                | I::LoadK { .. }
                | I::LoadI { .. }
                | I::LoadUnit { .. }
                | I::SetCallWitness { .. } => {}
                I::CallM { dst, .. } | I::Call { dst, .. } | I::CallG { dst, .. }
                    if pc == start && dst == root => {}
                _ => return None,
            }
            if pc > start {
                return None;
            }
            continue;
        }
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
            I::DropTyped { src, .. } => other(src) || start != 0,
            I::Ref { dst, src } => start != 0 && other(dst) && other(src),
            I::GetE { dst, idx, .. } => start != 0 && other(dst) && other(idx),
            I::Len { dst, .. } => start != 0 && other(dst),
            I::CmpI { dst, a, b, .. } | I::BinaryI { dst, a, b, .. } => {
                other(dst) && other(a) && other(b)
            }
            I::Concat { dst, a, b } | I::CmpG { dst, a, b, .. } => {
                start != 0 && other(dst) && other(a) && other(b)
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
            I::Jmp { offset } => (pc as i64 + i64::from(offset)) >= start as i64,
            I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                other(cond) && (pc as i64 + i64::from(offset)) >= start as i64
            }
            I::CallM {
                dst,
                receiver,
                args,
                ..
            } => {
                role != Body::Storage
                    && other(dst)
                    && disjoint(mask, args)
                    && (if start == 0 {
                        receiver == Reg(0)
                    } else {
                        other(receiver)
                    })
            }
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
                prove(m, target, Body::Storage)?;
                true
            }
            I::MemExtended { sub_op, .. } if role == Body::Storage => matches!(
                MemSubOpcode::from_byte(sub_op),
                Some(MemSubOpcode::ListStorageRead | MemSubOpcode::ListStorageResize)
            ),
            _ => false,
        };
        if !valid {
            return None;
        }
    }
    Some(mask)
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Caller,
    Armed,
    Running,
    Detached,
    Completed,
}

struct Grant {
    depth: usize,
    base: u32,
    caller: FunctionId,
    output: Reg,
    generation: (u32, u16),
    slots: u64,
    owner: Allocation,
    buffer: Allocation,
    capacity: usize,
    count: usize,
    pointer: Value,
    phase: Phase,
    awaiting: bool,
}

#[derive(Default)]
pub(super) struct Detach {
    proofs: ProofSlots<(FunctionId, Body), u64, 64>,
    grant: Maybe<Grant>,
}

impl Detach {
    fn body(&mut self, m: &VbcModule, id: FunctionId, role: Body) -> Maybe<u64> {
        let index = self.proofs.slot(id.0, (id, role), || prove(m, id, role))?;
        Some(*self.proofs.selected(index)?.1)
    }

    pub(super) fn cancel(&mut self) {
        self.grant = None;
    }

    pub(super) fn departing(&self, depth: usize) -> bool {
        self.grant.as_ref().is_some_and(|g| g.depth == depth)
    }

    pub(super) fn begin(&mut self, depth: usize, plain: bool) {
        if let Some(g) = &mut self.grant {
            if g.phase == Phase::Caller && depth != g.depth {
                return;
            }
            if g.awaiting || (g.phase == Phase::Caller && !plain) {
                self.cancel();
            } else {
                g.awaiting = true;
            }
        }
    }

    pub(super) fn end(&mut self) {
        if self.grant.as_ref().is_some_and(|g| g.awaiting) {
            self.cancel();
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
            || state.registers.top() > 1024
            || owner.address == buffer.address
            || capacity == 0
            || state.transient.local_lists.detach.grant.is_some()
        {
            return None;
        }
        let slots = state.transient.local_lists.detach.body(
            &state.module,
            p.function,
            Body::Consumer {
                resume: p.pc,
                output: root,
            },
        )?;
        if (0..p.reg_count).any(|i| aliases(slots, Reg(i)) && p.receiver_may_be_borrowed(Reg(i)))
            || (0..state.registers.top() as u32).any(|i| {
                let v = state.registers.get_absolute(i);
                v.is_cbgr_regref()
                    && v.cbgr_regref_abs() >= p.reg_base
                    && v.cbgr_regref_abs() < frame.reg_base
                    && aliases(slots, Reg((v.cbgr_regref_abs() - p.reg_base) as u16))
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
            awaiting: false,
        };
        grant.header(state, result, count)?;
        state.transient.local_lists.detach.grant = Some(grant);
        Some(())
    }

    pub(in crate::interpreter) fn cancel_detach(&mut self) {
        self.detach.cancel();
    }

    pub(in crate::interpreter) fn selected_detach(
        state: &mut InterpreterState,
        id: FunctionId,
        receiver_reg: Reg,
        receiver: Value,
        args: RegRange,
        mutable: bool,
    ) {
        let Some(g) = state.transient.local_lists.detach.grant.as_ref() else {
            return;
        };
        if !g.awaiting {
            return;
        }
        // An explicit Deref hop or an implicit receiver substitution cannot
        // discharge the original operand proof. The actual selected frame
        // must consume exactly the closed range checked on the wire.
        let same = state.get_reg(receiver_reg).to_bits() == receiver.to_bits();
        let admitted = if g.phase == Phase::Caller {
            state.call_stack.depth() == g.depth
                && !aliases(g.slots, receiver_reg)
                && disjoint(g.slots, args)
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
                    .body(&state.module, id, Body::Destructor)
                    .is_some()
        };
        let ledger = &mut state.transient.local_lists.detach;
        if !same || !admitted {
            ledger.cancel();
        } else if let Some(g) = ledger.grant.as_mut() {
            g.awaiting = false;
        }
    }

    pub(in crate::interpreter) fn arm_detach(
        state: &mut InterpreterState,
        src: Reg,
        value: Value,
        plan: &DropPlan,
    ) {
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
            && !g.awaiting
            && g.depth == state.call_stack.depth()
            && f.function == g.caller
            && f.reg_base == g.base
            && eligible(state, g.caller)
            && eligible(state, *function)
            && aliases(g.slots, src)
            && state.get_reg(g.output).to_bits() == value.to_bits()
            && slot_generation(state, g.base, g.output) == Some(g.generation)
            && g.header(state, value, g.count).is_some()
            && matches!(plan.list_element(&state.module), Ok(Some(_)))
            && state
                .transient
                .local_lists
                .detach
                .body(&state.module, *function, Body::Destructor)
                .is_some()
        {
            g.phase = Phase::Armed;
            state.transient.local_lists.detach.grant = Some(g);
        }
    }

    // Ordinary transient ownership is always cancelled. Preserve just one
    // sealed grant for exactly one nested entry and matched normal exit.
    pub(in crate::interpreter) fn boundary(&mut self, entering: Maybe<usize>) {
        let grant = self.detach.grant.take().and_then(|mut g| {
            g.phase = match (entering, g.phase) {
                (Some(n), Phase::Armed) if n == g.depth => Phase::Running,
                (None, Phase::Detached) => Phase::Completed,
                _ => return None,
            };
            Some(g)
        });
        self.interrupt();
        self.detach.grant = grant;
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
            && !g.awaiting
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
            && !g.awaiting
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
