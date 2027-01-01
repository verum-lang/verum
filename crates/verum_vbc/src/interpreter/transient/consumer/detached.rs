//! Confinement of a returned append builder in the consuming frame.
//! This proves where the owner may be observed, not that a particular
//! allocation can be reclaimed. The dynamic grant still seals the call
//! operands, both allocation identities and the completed destructor.
use super::{
    Body, FunctionId, I, List, Maybe, Reg, RegRange, VbcModule, Vocabulary, decode_instruction,
};

mod last_reader;
mod split;
mod successor;

const WORD_BITS: usize = u64::BITS as usize;
const WORDS: usize = 16;

// Bound by the existing physical-register scan at transfer. Membership is
// constant time for any register, even when the owner is above the first word.
#[derive(Clone, Copy, Default)]
pub(in crate::interpreter) struct DetachedSlots {
    words: [u64; WORDS],
    // Only a constructor slot with a proven earlier value handoff can
    // account for an old implicit receiver bit. Any new grant revokes it.
    pub constructor: Maybe<Reg>,
    // Only a unary method can be discharged by the numeric hook.
    pub has_plain_arguments: bool,
    // A preceding call or a witnessed consumer also needs the history
    // of the original, unexposed entry frame.
    pub requires_entry: bool,
    // An empty formal range alone says nothing about implicit arguments.
    // The value is a wire resume PC, never an instruction index. A copy
    // in the current grant is cleared only by an actual selected handler.
    pub witnessed_unary: Maybe<u16>,
}

impl DetachedSlots {
    pub const LIMIT: usize = WORDS * WORD_BITS;

    // A closed reader reports all owner and address slots together. This
    // mask is usable only while that reader's dynamic loan remains active.
    pub fn from_table(mask: u64, root: Reg) -> Maybe<Self> {
        let mut slots = Self::default();
        slots.words[0] = mask;
        (usize::from(root.0) < WORD_BITS && slots.contains(root)).then_some(slots)
    }

    pub fn intersects(&self, other: &Self) -> bool {
        self.intersects_prefix(&other.words)
    }

    /// Physical bits start at r0. Missing high words are zero. A mask
    /// beyond this owner's representable range cannot prove disjointness.
    #[inline]
    pub fn intersects_prefix(&self, words: &[u64]) -> bool {
        if let [word] = words {
            return self.words[0] & *word != 0;
        }
        words.len() > WORDS || self.words.iter().zip(words).any(|(a, b)| a & b != 0)
    }

    pub fn contains(&self, reg: Reg) -> bool {
        let i = usize::from(reg.0);
        self.words
            .get(i / WORD_BITS)
            .is_none_or(|word| word & (1 << (i % WORD_BITS)) != 0)
    }

    pub fn disjoint(&self, args: RegRange) -> bool {
        (0..u16::from(args.count)).all(|i| {
            args.start
                .0
                .checked_add(i)
                .is_some_and(|slot| !self.contains(Reg(slot)))
        })
    }

    // The compiler can place the register initializers after the return.
    // Follow just the unconditional path to the publishing call. A branch
    // or a handler may never enter that path from the protected body.
    fn prefix(body: &Body<'_>, publisher: usize) -> Maybe<List<bool>> {
        let mut before = List::from(vec![false; body.steps.len()]);
        let mut index = 0;
        loop {
            let step = body.steps.get(index)?;
            if index == publisher + 1 || std::mem::replace(&mut before[index], true) {
                return None;
            }
            if index == publisher {
                break;
            }
            index = if step.fallthrough {
                if step.target.is_some() && !step.handler {
                    return None;
                }
                index + 1
            } else {
                step.target?
            };
        }
        Some(before)
    }

    // A branch before construction may return early or choose a different
    // search. It cannot lend a future owner slot. The publishing Call is the
    // sole edge between those initializers and the read-only suffix. This
    // also excludes a live handler installed before the allocation.
    fn indexed_prefix(
        m: &VbcModule,
        body: &Body<'_>,
        publisher: usize,
        root: Reg,
    ) -> Maybe<List<bool>> {
        let mut before = List::from(vec![false; body.steps.len()]);
        for (i, step) in body.steps.iter().enumerate() {
            before[i] = i <= publisher;
            if step.target.is_some_and(|j| (j <= publisher) != before[i]) {
                return None;
            }
            let mut pc = step.pc;
            let op = decode_instruction(body.wire, &mut pc).ok()?;
            if i == publisher {
                if !matches!(op, I::Call { dst, .. } if dst == root) {
                    return None;
                }
                continue;
            }
            match op {
                I::Mov { .. }
                | I::Nop
                | I::LoadI { .. }
                | I::LoadUnit { .. }
                | I::CmpI { .. }
                | I::BinaryI { .. }
                | I::Jmp { .. }
                | I::JmpIf { .. }
                | I::JmpNot { .. }
                | I::Ret { .. }
                | I::RetV
                | I::GetE { .. }
                | I::Len { .. }
                | I::MakeVariantTyped { .. }
                | I::SetVariantData { .. }
                | I::DropTyped { .. }
                | I::CloneTyped {
                    type_ref: crate::TypeRef::Concrete(crate::TypeId::INT | crate::TypeId::U8),
                    ..
                } => {}
                I::TryBegin { .. } | I::TryEnd | I::RethrowException if i > publisher => {}
                I::TextExtended { .. } | I::CallG { .. }
                    if i < publisher && super::appends::closed_operands(m, &op) => {}
                _ => return None,
            }
        }
        Some(before)
    }

    // A may-copy closure with no kills. Each register enters the queue
    // once, and each Mov is visited at most once after decoding.
    fn copies(body: &Body<'_>, before: &[bool], width: usize, root: Reg) -> Maybe<Self> {
        let mut heads = List::from(vec![None; width]);
        let mut edges = List::new();
        for (index, step) in body.steps.iter().enumerate() {
            if before[index] {
                continue;
            }
            // Include even cold instructions and handlers. The only
            // exception is the proved, non-reenterable initializer path.
            if *body.wire.get(step.pc)? == super::Opcode::Mov.to_byte() {
                let src = step.reads[0]?;
                let dst = step.writes?;
                let previous = heads[usize::from(src.0)].replace(edges.len());
                edges.push((dst, previous));
            }
        }
        let mut slots = Self::default();
        let mut pending = List::new();
        let mut enqueue = |reg: Reg, pending: &mut List<Reg>| {
            if !slots.contains(reg) {
                let i = usize::from(reg.0);
                slots.words[i / WORD_BITS] |= 1 << (i % WORD_BITS);
                pending.push(reg);
            }
        };
        enqueue(root, &mut pending);
        while let Some(reg) = pending.pop() {
            let mut edge = heads[usize::from(reg.0)];
            while let Some(index) = edge {
                let (dst, previous) = edges[index];
                enqueue(dst, &mut pending);
                edge = previous;
            }
        }
        Some(slots)
    }

    pub fn prove(module: &VbcModule, id: FunctionId, resume: u32, root: Reg) -> Maybe<Self> {
        let f = module.get_function(id)?;
        let width = usize::from(f.register_count);
        if f.id != id
            || width > Self::LIMIT
            || f.params.len() > width
            || usize::from(root.0) >= width
            || f.closure_capture_count.is_some()
            || f.is_generator
            || !f.contexts.is_empty()
        {
            return None;
        }
        let normal = Body::read_with(module, f, Vocabulary::ReturnedList, None);
        let views = normal.is_none();
        let body = normal.or_else(|| Body::read_with(module, f, Vocabulary::Views, None))?;
        let start = body.index(resume as usize)?;
        let publisher = start.checked_sub(1)?;
        let prefix = (!views).then(|| Self::prefix(&body, publisher)).flatten();
        let indexed = prefix.is_none();
        let before = prefix.or_else(|| Self::indexed_prefix(module, &body, publisher, root))?;
        let mut slots = Self::copies(&body, &before, width, root)?;
        slots.has_plain_arguments = body.steps.iter().enumerate().any(|(i, s)| {
            !before[i] && s.plain_method && s.args.is_some_and(|args| args.count != 0)
        });
        let mut staged = List::from(vec![false; body.steps.len()]);
        let mut requires_entry = false;
        let mut witnessed_unary = None;
        let owner = |r| slots.contains(r);
        if (0..f.params.len()).any(|i| owner(Reg(i as u16))) {
            return None;
        }

        // No outstanding reference to an owner slot at publication. No
        // branch or exception can re-enter the unprotected prefix.
        let mut drops = List::new();
        let mut binding = None;
        for (index, step) in body.steps.iter().enumerate() {
            // Body::read_with resolves branch targets and requires every
            // falling-through instruction to have a successor.
            if step
                .target
                .is_some_and(|target| before[target] && (!before[index] || step.handler))
                || !before[index] && step.fallthrough && before[index + 1]
            {
                return None;
            }
            let mut pc = step.pc;
            let op = decode_instruction(body.wire, &mut pc).ok()?;
            if before[index] {
                if indexed {
                    if step.args.is_some_and(|args| !slots.disjoint(args)) {
                        return None;
                    }
                    continue;
                }
                match op {
                    I::Ref { src, .. } if !owner(src) => {}
                    I::Mov { .. }
                    | I::Jmp { .. }
                    | I::TryBegin { .. }
                    | I::LoadK { .. }
                    | I::LoadI { .. }
                    | I::LoadUnit { .. } => {}
                    I::SetCallWitness { .. } if index + 1 == publisher => {}
                    I::SetCallWitness { .. } if body.steps.get(index + 1)?.plain_method => {
                        requires_entry = true;
                    }
                    I::CallM { dst, .. } | I::Call { dst, .. } | I::CallG { dst, .. }
                        if index == publisher && dst == root => {}
                    // Before publication a call cannot read the new owner.
                    // It can expose a register that will later hold it.
                    // Exclude explicit operands here, and recheck actual
                    // receiver history before both publication and cleanup.
                    I::Call { dst, args, .. } | I::CallM { dst, args, .. }
                        if !owner(dst)
                            && !step.receiver.is_some_and(owner)
                            && slots.disjoint(args)
                            && !owner(args.start) =>
                    {
                        requires_entry = true;
                    }
                    _ => return None,
                }
                if index == publisher && step.args.is_none() {
                    return None;
                }
                continue;
            }
            // A bound method bypasses the dynamic plain-method guard.
            // Require exact binding. Sealed entries suspend at a direct Call
            // until an ordinary frame is confirmed. CallM must select a
            // frame or an explicit numeric operation. CallG has no such guard:
            // prove a non-interceptible body with the exact argument
            // count. As for Call, check the whole range and destination.
            // A scalar math envelope was fully decoded, including both
            // registers. Keep the extended consumer on a sealed entry so
            // every intervening direct call must confirm its actual frame.
            if matches!(op, I::ChkRef { .. } | I::Deref { .. } | I::MathExtended { .. }) {
                // Explicit operands still pass the alias checks below.
                // The address is checked independently in the live entry.
                requires_entry = true;
            }
            if let I::SetCallWitness { ref type_args } = op {
                let next = body.steps.get(index + 1)?;
                if type_args.is_empty()
                    || !type_args.iter().all(crate::mono::is_concrete_type)
                    || !next.plain_method
                {
                    return None;
                }
                let args = next.args?;
                if args.count == 0 {
                    // Refuse even a hidden first argument overlapping the
                    // owner. Require positive dispatch evidence at this
                    // particular site, not just another call of equal arity.
                    if owner(args.start)
                        || usize::from(args.start.0) >= width
                        || witnessed_unary.is_some()
                    {
                        return None;
                    }
                    witnessed_unary = Some(u16::try_from(body.steps.get(index + 2)?.pc).ok()?);
                }
                // This is type evidence only. The actual selected handler
                // must still establish the precise runtime operands.
                staged[index + 1] = true;
                requires_entry = true;
            }
            if step.receiver.is_some() && !step.plain_method && step.exact_call.is_none()
                || step.args.is_some_and(|args| !slots.disjoint(args))
                || matches!(op, I::CallG { .. }) && !super::appends::closed_operands(module, &op)
            {
                return None;
            }
            match op {
                I::Mov { src, dst } if owner(src) && owner(dst) => {}
                I::Len { dst, .. } if !owner(dst) => {}
                I::GetE { dst, idx, .. } if !owner(dst) && !owner(idx) => {}
                I::DropTyped { src, .. } if owner(src) => {
                    if binding.replace(src).is_some_and(|previous| src != previous) {
                        return None;
                    }
                    drops.push(index);
                }
                _ if step.writes.is_some_and(owner)
                    || step.reads.iter().flatten().copied().any(owner) =>
                {
                    return None;
                }
                _ => {}
            }
        }
        let binding = binding?;
        // Synchronous cleanup saves and restores r0. A branch or handler
        // entering a call past its witness is never a closed dispatch.
        if requires_entry
            && (owner(Reg(0))
                || !f.params.is_empty()
                || body
                    .steps
                    .iter()
                    .any(|s| s.target.is_some_and(|i| staged[i])))
        {
            return None;
        }
        // No alias can be read or rebound after retirement, including via
        // a backedge. The unwind copy of the same typed cleanup sees a
        // cleared slot. Include all handlers even on unobserved paths.
        body.walk_from(drops, true, None, |step| {
            // No reference dispatch guard survives retirement either.
            let mut pc = step.pc;
            if matches!(
                decode_instruction(body.wire, &mut pc).ok()?,
                I::ChkRef { .. } | I::Deref { .. }
            ) {
                return None;
            }
            // No grant survives the owning drop. A later unresolved call
            // could inspect implicit operands before any guard can stop it.
            if step.args.is_some() && step.exact_call.is_none() {
                return None;
            }
            if step.writes.is_some_and(owner) || step.reads.iter().flatten().copied().any(owner) {
                let mut pc = step.pc;
                if !matches!(decode_instruction(body.wire, &mut pc).ok()?,
                    I::DropTyped { src, .. } if src == binding)
                {
                    return None;
                }
            }
            Some(true)
        })?;
        slots.witnessed_unary = witnessed_unary;
        slots.requires_entry = requires_entry;
        Some(slots)
    }
}
