//! Keep generic List accesses separate from packed-array projections. The
//! register carrying a List is not evidence by itself. Require one selected
//! NewByteList and account for every alias of its local storage.
use super::InstructionFlow;
use crate::llvm::{
    Result,
    array_storage::{
        ContainerInputs,
        operands::{Assignment, Operands},
    },
};
use verum_common::{List, Maybe, Set};
use verum_vbc::{
    array_storage::ArrayResultFact,
    instruction::{Instruction as I, MemSubOpcode, Reg},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::llvm) enum Obligation {
    Slot(usize, Reg),
    ValueInput(usize, Reg),
    Retire(usize, Reg, verum_vbc::TypeId),
    Object(usize, Reg, Reg),
    SharedObject(usize, Reg, Reg),
    SharedForward { pc: usize, index: usize, source: Reg },
    PriorReceiver(usize, Reg),
    // Source and runtime dispatch are distinguished only after lowering.
    Receiver {
        pc: usize,
        source: Reg,
        carrier: Reg,
        slot: bool,
    },
    Forward {
        pc: usize,
        source: Reg,
        index: usize,
        carrier: Reg,
    },
}

#[derive(Clone, Copy)]
enum Source {
    Local {
        allocation: usize,
        handoff: usize,
        temporary: Reg,
        mixed: bool,
    },
    Parameter {
        receiver: bool,
    },
}

#[derive(Clone, Default, PartialEq, Eq)]
struct State {
    live: bool,
    // A possible alias is enough to require a proof, including at joins.
    aliases: Set<Reg>,
    addressed: Set<Reg>,
    // A shared object word must never be adapted like a mutable local slot.
    shared: Set<Reg>,
    // Substitution requires a handle from the same owner on every path.
    certain: Set<Reg>,
    // Only operations able to reach a read or a forwarded loan carry
    // requirements. A later unrelated operation must not veto an earlier read.
    pending: Set<Obligation>,
    receivers: Set<(usize, Reg)>,
}

fn merge(prior: &mut Maybe<State>, incoming: &Maybe<State>) -> bool {
    let Some(old) = prior.as_mut() else {
        return false;
    };
    let Some(new) = incoming.as_ref().filter(|new| old.live == new.live) else {
        *prior = None;
        return true;
    };
    let before = (
        old.aliases.len(),
        old.addressed.len(),
        old.shared.len(),
        old.certain.len(),
        old.pending.len(),
        old.receivers.len(),
    );
    old.aliases.extend(new.aliases.iter().copied());
    old.addressed.extend(new.addressed.iter().copied());
    old.certain.retain(|reg| {
        new.certain.contains(reg) && old.shared.contains(reg) == new.shared.contains(reg)
    });
    old.shared.extend(new.shared.iter().copied());
    old.pending.extend(new.pending.iter().copied());
    old.receivers.extend(new.receivers.iter().copied());
    before
        != (
            old.aliases.len(),
            old.addressed.len(),
            old.shared.len(),
            old.certain.len(),
            old.pending.len(),
            old.receivers.len(),
        )
}

// Additional conventions for the *selected* source body of a List method.
// Storage operations mutate the List header or backing allocation, never
// the caller's cell. No other operand can carry this loan.
fn source_roles(op: &I, root: Reg, aliases: &Set<Reg>, receiver: bool) -> Maybe<Operands> {
    use verum_vbc::{
        encoding::{decode_record_field_projection, decode_reg},
        instruction::{CbgrSubOpcode, TextSubOpcode},
    };
    let mut roles = Operands::default();
    roles.assignment = match op {
        I::GetF {
            obj,
            field_idx: 0 | 1,
            dst,
        } if receiver && *obj == root => Assignment::Overwrite(*dst),
        I::SetF {
            obj,
            field_idx: 0,
            value,
        } if receiver && *obj == root && !aliases.contains(value) => Assignment::None,
        I::Concat { dst, a, b } if !aliases.contains(a) && !aliases.contains(b) => {
            Assignment::Overwrite(*dst)
        }
        I::TextExtended { sub_op, operands }
            if matches!(TextSubOpcode::from_byte(*sub_op), Some(TextSubOpcode::IntToText | TextSubOpcode::AsBytes)) =>
        {
            let mut cursor = 0;
            let dst = decode_reg(operands, &mut cursor).ok()?;
            let src = decode_reg(operands, &mut cursor).ok()?;
            if cursor != operands.len() || aliases.contains(&src) {
                return None;
            }
            Assignment::Overwrite(dst)
        }
        // An unrelated record field or capability view can coexist with
        // the loan. Neither operation may derive a new alias from it.
        I::CbgrExtended { sub_op, operands } if matches!(
            CbgrSubOpcode::from_byte(*sub_op),
            Some(CbgrSubOpcode::RefField | CbgrSubOpcode::CapAttenuate)
        ) => {
            let [dst, source] = if *sub_op == CbgrSubOpcode::RefField.to_byte() {
                decode_record_field_projection(operands, &mut 0).ok()?.0
            } else {
                let mut cursor = 0;
                let dst = decode_reg(operands, &mut cursor).ok()?;
                let src = decode_reg(operands, &mut cursor).ok()?;
                if operands.len() != cursor + 2 {
                    return None;
                }
                [dst, src]
            };
            if aliases.contains(&source) {
                return None;
            }
            Assignment::Overwrite(dst)
        }
        I::MemExtended { sub_op, operands } => {
            let arity = match MemSubOpcode::from_byte(*sub_op)? {
                MemSubOpcode::ListStorageWrite => 2,
                MemSubOpcode::ListStorageRead | MemSubOpcode::ListStorageResize => 1,
                MemSubOpcode::ListStorageStride => 0,
                _ => return Operands::decode(op),
            };
            let mut cursor = 0;
            let dst = decode_reg(operands, &mut cursor).ok()?;
            let owner = decode_reg(operands, &mut cursor).ok()?;
            if owner != root {
                return None;
            }
            for _ in 0..arity {
                if aliases.contains(&decode_reg(operands, &mut cursor).ok()?) {
                    return None;
                }
            }
            if cursor != operands.len() {
                return None;
            }
            Assignment::Overwrite(dst)
        }
        _ => return Operands::decode(op),
    };
    Some(roles)
}

struct Region<'a> {
    direct: Maybe<&'a Set<usize>>,
    root: Reg,
    source: Source,
    required: Set<Obligation>,
    cleanup_slots: Set<Reg>,
}

impl Region<'_> {
    // A receiver from an earlier use of the same register may have been
    // passed by address. Require a non-capturing builtin or a private slot.
    fn check_place(&mut self, state: &State, dst: Reg) -> Maybe<()> {
        if state.addressed.contains(&dst) || dst != self.root && self.cleanup_slots.contains(&dst) {
            return None;
        }
        for &(site, reg) in &state.receivers {
            if reg == dst {
                self.required.insert(Obligation::PriorReceiver(site, reg));
            }
        }
        Some(())
    }

    fn step(&mut self, state: &mut State, pc: usize, op: &I) -> Maybe<()> {
        let root = self.root;
        let handle = |reg: Reg| match self.source {
            Source::Local { temporary, .. } => reg == root || reg == temporary,
            Source::Parameter { .. } => false,
        };
        let mut alias = false;
        let mut shared = false;
        let decoded = match op {
            I::TryBegin { .. } | I::TryEnd | I::RethrowException => return Some(()),
            I::AsVar { dst, value, .. } if !state.aliases.contains(value) => {
                let mut roles = Operands::default();
                roles.assignment = Assignment::Overwrite(*dst);
                roles
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::SliceLen as u8 =>
            {
                let mut cursor = 0;
                let _dst = verum_vbc::encoding::decode_reg(operands, &mut cursor).ok()?;
                let src = verum_vbc::encoding::decode_reg(operands, &mut cursor).ok()?;
                if state.aliases.contains(&src) {
                    return None;
                }
                Operands::decode(op)?
            }
            I::JmpCmp { a, b, .. } if state.aliases.contains(a) || state.aliases.contains(b) => {
                return None;
            }
            _ if matches!(self.source, Source::Parameter { .. }) => source_roles(
                op,
                root,
                &state.aliases,
                matches!(self.source, Source::Parameter { receiver: true }),
            )?,
            _ => Operands::decode(op)?,
        };
        let dst = match decoded.assignment {
            Assignment::None => None,
            Assignment::Move(dst, _) | Assignment::Allocate(dst) | Assignment::Overwrite(dst) => {
                Some(dst)
            }
            // Tuple unpack has multiple simultaneous destinations. A
            // disjoint range preserves every alias of a forwarded loan.
            // The ordinary escape check below still checks its input.
            Assignment::OverwriteRange(range)
                if matches!(self.source, Source::Parameter { .. })
                    && !range.iter().any(|reg| reg == root || state.aliases.contains(&reg)) =>
            {
                None
            }
            Assignment::OverwriteRange(_) | Assignment::OverwritePair(_, _) => return None,
        };

        if let Source::Local {
            allocation,
            handoff,
            temporary,
            ..
        } = self.source
        {
            if pc == allocation {
                self.check_place(state, temporary)?;
                self.check_place(state, root)?;
                if state.live || decoded.escapes.iter().any(|reg| state.aliases.contains(reg)) {
                    return None;
                }
                state.live = true;
                state.shared.remove(&temporary);
                state.aliases.insert(temporary);
                state.certain.insert(temporary);
                return Some(());
            }
            // Only the proved literal initializer may populate the
            // temporary before handoff. Still interpret each LoadI so
            // that reusing its destination retires any previous alias.
            if pc > allocation && pc < handoff && let I::ListPush { list, val } = op {
                return (state.live
                    && *list == temporary
                    && state.certain.contains(list)
                    && !state.aliases.contains(val))
                    .then_some(());
            }
            if pc == handoff {
                if !state.live || !state.certain.contains(&temporary) {
                    return None;
                }
                state.shared.remove(&root);
                state.aliases.insert(root);
                state.certain.insert(root);
                return Some(());
            }
        }
        // A loop may allocate another object into the same cell only
        // after retiring the previous one. Keep possible aliases as
        // stale until each is overwritten. A later loan must establish
        // the actual destructor at the precise retirement site.
        if let Source::Local { mixed: false, .. } = self.source
            && let I::DropTyped { src, type_ref } = op
            && *src == root && state.live && state.certain.contains(src)
        {
            use verum_vbc::{TypeId, TypeRef};
            let TypeRef::Instantiated { base, args } = type_ref else {
                return None;
            };
            if !matches!(args.as_slice(), [TypeRef::Concrete(TypeId::U8)]) {
                return None;
            }
            state.live = false;
            state.certain.clear();
            state.pending.insert(Obligation::Retire(pc, root, *base));
            return (state.pending.len() <= 128).then_some(());
        }
        if state.live && dst == Some(root) {
            return None;
        }
        let aliases = &state.aliases;
        match op {
            I::Mov { src, .. } if aliases.contains(src) => {
                if handle(*src) || !state.certain.contains(src) {
                    return None;
                }
                alias = true;
                shared = state.shared.contains(src);
            }
            I::Ref { dst, src } if aliases.contains(src) => {
                if *src != root || handle(*dst) || !state.certain.contains(src)
                    || !matches!(self.source, Source::Local { mixed: false, .. })
                {
                    return None;
                }
                alias = true;
                shared = true;
                state.pending.insert(Obligation::SharedObject(pc, *dst, *src));
            }
            I::RefLocal { dst, src } | I::RefMut { dst, src } if aliases.contains(src) => {
                if *src != root
                    || !handle(root)
                    || (matches!(self.source, Source::Local { mixed: false, .. })
                        && matches!(op, I::RefMut { .. }))
                {
                    return None;
                }
                alias = true;
                self.required.insert(if matches!(op, I::RefLocal { .. }) {
                    Obligation::Slot(pc, *dst)
                } else {
                    Obligation::Object(pc, *dst, *src)
                });
            }
            I::CallM { receiver, args, .. } if aliases.contains(receiver) => {
                if !state.certain.contains(receiver)
                    || state.shared.contains(receiver)
                    || (handle(*receiver) && *receiver != root)
                    || args.iter().any(|arg| aliases.contains(&arg))
                {
                    return None;
                }
                let local = matches!(self.source, Source::Local { .. });
                let proof = Obligation::Receiver {
                    pc,
                    source: *receiver,
                    carrier: if local { root } else { *receiver },
                    slot: local && !handle(*receiver),
                };
                if matches!(self.source, Source::Parameter { .. })
                    || (*receiver == root && self.direct.is_some_and(|pcs| pcs.contains(&pc)))
                    || (matches!(self.source, Source::Local { mixed: false, .. })
                        && !handle(*receiver))
                {
                    self.required.extend(state.pending.iter().copied());
                    self.required.insert(proof);
                } else {
                    state.pending.insert(proof);
                }
            }
            I::CallM { receiver, args, .. } => {
                if args.iter().any(|reg| aliases.contains(&reg)) {
                    return None;
                }
                state.receivers.insert((pc, *receiver));
                state.addressed.extend(args.iter());
            }
            I::CallG { args, .. }
                if matches!(self.source, Source::Local { .. })
                    && args.iter().any(|reg| aliases.contains(&reg)) =>
            {
                return None;
            }
            I::Call { args, .. } | I::CallG { args, .. } => {
                for (index, reg) in args.iter().enumerate() {
                    if aliases.contains(&reg) {
                        if handle(reg) || !state.certain.contains(&reg) {
                            return None;
                        }
                        let carrier = if matches!(self.source, Source::Parameter { .. }) {
                            reg
                        } else {
                            root
                        };
                        self.required.extend(state.pending.iter().copied());
                        self.required.insert(if state.shared.contains(&reg) {
                            Obligation::SharedForward { pc, source: reg, index }
                        } else {
                            Obligation::Forward { pc, source: reg, index, carrier }
                        });
                    } else {
                        state.addressed.insert(reg);
                    }
                }
            }
            // Range lowering can omit the hint even for a local owner.
            // Both forwarded parameters and independent allocations must
            // already be proven and the native object read must be present.
            // Mixed accesses keep their separate container requirements.
            I::Len { arr, type_hint: 0, .. }
                if *arr == root && state.live && state.certain.contains(arr)
                    && !matches!(self.source, Source::Local { mixed: true, .. }) =>
            {
                self.required.insert(Obligation::ValueInput(pc, *arr));
            }
            I::Len { arr, type_hint, .. }
                if aliases.contains(arr)
                    && (*type_hint != 1 || !state.certain.contains(arr) || *arr != root) =>
            {
                return None;
            }
            I::Ret { value } if aliases.contains(value) => return None,
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } if aliases.contains(cond) => {
                return None;
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte()
                    && decoded.projection.is_some_and(|reg| aliases.contains(&reg)) =>
            {
                use verum_vbc::encoding::{ProjectionAccess, SliceProjectionLayout};
                let mut cursor = 0;
                let ([_, base, start, len], layout) =
                    SliceProjectionLayout::decode(operands, &mut cursor).ok()?;
                // A shared dynamic view reads the object's backing storage.
                // It never projects from the caller's register cell. Require
                // the emitted object read as well as the VBC borrow mode.
                if matches!(self.source, Source::Local { mixed: true, .. })
                    || cursor != operands.len()
                    || layout.stride != 0
                    || layout.access != ProjectionAccess::Shared
                    || base != root
                    || !state.certain.contains(&base)
                    || aliases.contains(&start)
                    || aliases.contains(&len)
                {
                    return None;
                }
                self.required.insert(Obligation::ValueInput(pc, base));
            }
            I::GetE { arr, idx, .. } if aliases.contains(arr) => {
                if *arr != root || !state.certain.contains(arr) || aliases.contains(idx) {
                    return None;
                }
                if !handle(root) {
                    self.required.insert(Obligation::ValueInput(pc, *arr));
                }
            }
            I::SetE { arr, idx, value }
                if aliases.contains(arr)
                    && (*arr != root
                        || !handle(root)
                        || aliases.contains(idx)
                        || aliases.contains(value)) =>
            {
                return None;
            }
            _ => {
                if decoded.escapes.iter().any(|reg| aliases.contains(reg))
                    || decoded.projection.is_some_and(|reg| aliases.contains(&reg))
                    || decoded
                        .packed_base
                        .is_some_and(|reg| aliases.contains(&reg))
                {
                    return None;
                }
                if decoded.takes_places {
                    state.addressed.extend(decoded.escapes.iter().copied());
                }
            }
        }
        if let Some(dst) = dst {
            state.shared.remove(&dst);
            state.aliases.remove(&dst);
            state.certain.remove(&dst);
            if alias {
                self.check_place(state, dst)?;
                if shared {
                    state.shared.insert(dst);
                }
                state.aliases.insert(dst);
                state.certain.insert(dst);
            }
        }
        (state.aliases.len() <= 64
            && state.receivers.len() <= 128
            && state.pending.len() <= 128
            && state.addressed.len() <= 128
            && self.required.len() <= 256)
            .then_some(())
    }
}

impl InstructionFlow {
    /// Recognize one fresh byte list and its handoff, including literal
    /// elements. No jump may enter after allocation, even at the final move.
    /// Each pair belongs to only one allocation, so scans cannot overlap.
    fn local_byte_list(&self, body: &[I], allocation: usize, mixed: bool) -> Maybe<(Reg, Source)> {
        let op = &body[allocation];
        if !matches!(op, I::MemExtended { sub_op, .. } if *sub_op == MemSubOpcode::NewByteList.to_byte())
            || !self.reachable[allocation]
        {
            return None;
        }
        let Assignment::Overwrite(temporary) = Operands::decode(op)?.assignment else {
            return None;
        };
        let next_block = self.starts.partition_point(|&pc| pc <= allocation);
        let end = self.starts.get(next_block).copied().unwrap_or(body.len());
        let mut pc = allocation + 1;
        while pc < end {
            match body[pc] {
                I::Mov { dst, src } if src == temporary && dst != temporary => {
                    return Some((dst, Source::Local {
                        allocation,
                        handoff: pc,
                        temporary,
                        mixed,
                    }));
                }
                I::LoadI { dst, value }
                    if dst != temporary
                        && u8::try_from(value).is_ok()
                        && pc + 1 < end
                        && matches!(body[pc + 1], I::ListPush { list, val }
                            if list == temporary && val == dst) =>
                {
                    pc += 2;
                }
                _ => return None,
            }
        }
        None
    }

    fn list_region(&self, body: &[I], root: Reg, source: Source, direct: Maybe<&Set<usize>>) -> Result<Maybe<Set<Obligation>>> {
        let cleanup = super::unwind_cleanup_ranges(body);
        // Exceptional successors have no normal continuation. They may
        // destroy the owner but must not destroy a borrowed argument or a
        // forwarding temporary as though it were another owner.
        let mut cleanup_slots = Set::new();
        for (&start, &end) in &cleanup {
            for op in &body[start..end] {
                if let I::DropTyped { src, .. } = op {
                    cleanup_slots.insert(*src);
                }
            }
        }
        let mut region = Region {
            direct,
            root,
            source,
            required: Set::new(),
            cleanup_slots,
        };
        let forwarded = matches!(source, Source::Parameter { .. });
        let observes_reads = matches!(source, Source::Local { mixed: true, .. });
        let mut entry = State::default();
        if forwarded {
            if region.cleanup_slots.contains(&root) {
                return Ok(None);
            }
            entry.live = true;
            entry.aliases.insert(root);
            entry.certain.insert(root);
        }
        let mut ok = true;
        let mut budget = 16_384usize;
        self.propagate(body, Some(entry), &None, |block, state| {
            if !ok || cleanup.contains_key(&block.start) { return; }
            for pc in block {
                let op = &body[pc];
                if budget == 0 || matches!(op, I::TryBegin { handler_offset } if !pc.checked_add_signed(*handler_offset as isize).is_some_and(|handler| cleanup.contains_key(&handler))) {
                    ok = false;
                    return;
                }
                budget -= 1;
                // The read itself must pass the transfer. Just discarding
                // its outgoing state would admit an invalid final Len/GetE
                // when no subsequent access needs the same owner.
                let reads_owner = observes_reads
                    && matches!(op, I::GetE { arr, .. } | I::Len { arr, .. } if *arr == root);
                if reads_owner {
                    let Some(live) = state.as_ref().filter(|s| s.live && s.certain.contains(&root)) else {
                        ok = false;
                        return;
                    };
                    region.required.extend(live.pending.iter().copied());
                }
                if !state.as_mut().is_some_and(|s| region.step(s, pc, op).is_some()) {
                    *state = None;
                    if forwarded || reads_owner || matches!(op, I::Call { .. } | I::CallM { .. })
                        && region.required.iter().any(|item| matches!(item,
                            Obligation::Forward { pc: site, .. } | Obligation::SharedForward { pc: site, .. }
                            | Obligation::Receiver { pc: site, .. }
                            if *site == pc)) {
                        ok = false;
                        return;
                    }
                }
            }
        }, merge)?;
        Ok(ok.then_some(region.required))
    }

    pub(in crate::llvm) fn forwarded_list_uses(
        &self,
        body: &[I],
        reg: Reg,
        receiver: bool,
    ) -> Result<Maybe<Set<Obligation>>> {
        self.list_region(body, reg, Source::Parameter { receiver }, None)
    }

    /// A selected method may receive the same object representation from
    /// an owned literal without a local loan. Reuse the lifetime proof and
    /// its pending obligations. A receiver alone cannot prove an owner.
    pub(in crate::llvm) fn owned_list_receivers(
        &self,
        body: &[I],
        selected: &verum_common::Map<Reg, Set<usize>>,
        budget: &mut usize,
    ) -> Result<Set<Obligation>> {
        let mut required = Set::new();
        let mut seen = Set::new();
        for pc in 0..body.len() {
            let Some((root, source)) = self.local_byte_list(body, pc, false) else {
                continue;
            };
            let Some(sites) = selected.get(&root) else { continue };
            let Some(left) = budget.checked_sub(body.len()) else { break };
            *budget = left;
            if !seen.insert(root) {
                return Ok(Set::new());
            }
            if let Some(uses) = self.list_region(body, root, source, Some(sites))?
                && uses.iter().any(|op| matches!(op,
                    Obligation::Receiver { pc, source, slot: false, .. }
                        if *source == root && sites.contains(pc)))
            {
                required.extend(uses);
            }
        }
        Ok(required)
    }

    /// A function outside the mixed array region can still lend its
    /// independent List to a shared private callee. Only track these
    /// additional loans, never classify arbitrary reads in that body.
    pub(in crate::llvm) fn local_list_loans(
        &self,
        body: &[I],
        budget: &mut usize,
    ) -> Result<List<(Reg, Set<Obligation>)>> {
        let mut roots = List::new();
        let mut seen = Set::new();
        for pc in 0..body.len() {
            let Some((dst, source)) = self.local_byte_list(body, pc, false) else {
                continue;
            };
            if !seen.insert(dst) || seen.len() > 8 {
                return Ok(List::new());
            }
            let Some(left) = budget.checked_sub(body.len()) else {
                return Ok(List::new());
            };
            *budget = left;
            if let Some(uses) = self.list_region(body, dst, source, None)?
                && uses.iter().any(|item| {
                    matches!(
                        item,
                        Obligation::Forward { .. } | Obligation::SharedForward { .. }
                            | Obligation::Receiver { slot: true, .. }
                    )
                })
            {
                roots.push((dst, uses));
            }
        }
        Ok(roots)
    }

    pub(in crate::llvm) fn byte_list_inputs(
        &self,
        body: &[I],
    ) -> Result<Maybe<(ContainerInputs, Set<Obligation>)>> {
        if body.is_empty() || body.len()>4096 || !body.iter().any(|op| matches!(op,I::MemExtended{sub_op,..} if *sub_op==MemSubOpcode::NewByteArray.to_byte() || *sub_op==MemSubOpcode::NewTypedArray.to_byte())) {return Ok(None);}
        let mut inputs = ContainerInputs::new();
        let mut roots = Set::new();
        for (pc, op) in body.iter().enumerate() {
            if !self.reachable[pc] {
                continue;
            }
            match op {
                I::Len { arr, .. } | I::GetE { arr, .. } => {
                    inputs.insert(pc, (*arr, Some(ArrayResultFact::List)));
                    roots.insert(*arr);
                    if roots.len() > 8 {
                        return Ok(None);
                    }
                }
                I::SetE { .. } => return Ok(None),
                _ => {}
            }
        }
        if roots.is_empty() {
            return Ok(None);
        }
        let mut required = Set::new();
        // Resolve every generic root from its unique concrete producer.
        // Collect once, independent of the number of reads or list roots.
        let mut sources = verum_common::Map::new();
        for pc in 0..body.len() {
            if let Some((owner, source)) = self.local_byte_list(body, pc, true)
                && roots.contains(&owner)
                && sources.insert(owner, source).is_some()
            {
                return Ok(None);
            }
        }
        for root in roots {
            let Some(&source) = sources.get(&root) else {
                return Ok(None);
            };
            let Some(uses) = self.list_region(body, root, source, None)? else {
                return Ok(None);
            };
            required.extend(uses);
        }
        Ok(Some((inputs, required)))
    }
}
