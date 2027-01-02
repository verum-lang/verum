//! One forward side exit between otherwise independent, read-only loops.
//! A skipped arm is a Tier-0 boundary, never a source of native instructions.

use super::*;
use Instruction as I;

#[derive(Clone, Copy)]
pub(super) struct Span {
    pub(super) skip: usize,
    pub(super) take: usize,
    pub(super) head_end: usize,
    pub(super) tail: usize,
}

impl Span {
    pub(super) fn barrier(self, idx: usize, start: usize, head: &VerifiedOsrLoop) -> bool {
        if idx < self.head_end {
            head.region.instructions[idx - start].deopt_to_tier0
        } else {
            (self.skip..self.take).contains(&idx)
        }
    }

    // Preserve the one real fallthrough deopt at skip. Inside this
    // verified slice the remaining stubs have neither a predecessor nor
    // executable semantics. Their original PCs stay live in the VM.
    pub(super) fn prune(self, start: usize, region: &mut VerifiedScalarRegion) -> bool {
        let first = self.skip - start;
        let target = self.take - start;
        let ops = &mut region.instructions;
        let Some(shadow) = ops.as_slice().get(first..target) else {
            return false;
        };
        if first == 0
            || shadow.is_empty()
            || !shadow.iter().all(|i| i.deopt_to_tier0)
            || !matches!(ops[first - 1].branch_target, Some((taken, _, false)) if taken == target)
            || ops[first - 1].next_pc != ops[first].pc
        {
            return false;
        }
        if !region.has_calls && !region.has_runtime_ops && !region.has_inline_ref_deref {
            omit_tail_only_stores(ops.as_mut_slice(), first, target);
        }
        let dead = first + 1..target;
        if dead.is_empty() {
            return true;
        }
        if ops.iter().any(|op| {
            op.branch_target
                .is_some_and(|(idx, _, _)| dead.contains(&idx))
        }) {
            return false;
        }
        let removed = dead.len();
        drop(ops.drain(dead));
        region.pc_to_index.clear();
        for (idx, op) in ops.iter_mut().enumerate() {
            region.pc_to_index.insert(op.pc, idx);
            if let Some((dest, _, _)) = &mut op.branch_target
                && *dest >= target
            {
                *dest -= removed;
            }
        }
        // Embedded PCs are still the original physical byte offsets.
        ops.iter().all(|i| {
            i.branch_target
                .is_none_or(|(t, pc, _)| ops.get(t).is_some_and(|to| to.pc == pc))
        })
    }

    pub(super) fn permits(
        joined: &mut VerifiedOsrLoop,
        head: &VerifiedOsrLoop,
        tail: &VerifiedOsrLoop,
    ) -> bool {
        let region = &joined.region;
        if joined.exit_pcs != tail.exit_pcs
            || head.region.view_params != region.view_params
            || region.has_runtime_ops
            || region.has_calls
            || !infallible_boundary(head)
        {
            return false;
        }
        // The first loop must keep every guard, branch and interpretation
        // of the words it might publish before reaching its normal exit.
        for (old, new) in head
            .region
            .instructions
            .iter()
            .take(head.region.instructions.len() - 1)
            .zip(region.instructions.iter())
        {
            if old.pc != new.pc
                || old.next_pc != new.next_pc
                || old.instr != new.instr
                || old.deopt_to_tier0 != new.deopt_to_tier0
                || old.const_bits != new.const_bits
                || old.branch_target != new.branch_target
                || head.written_regs.iter().any(|&r| {
                    old.in_slot_kinds.get(usize::from(r)) != new.in_slot_kinds.get(usize::from(r))
                })
            {
                return false;
            }
        }
        // Head guards run first. On failure of a later tag the original
        // initialized window is still sufficient for the shorter entry.
        let mut seen = RegisterSet::default();
        let mut scalars = head.live_in_scalars.clone();
        for &(r, kind) in &scalars {
            if !joined.live_in_scalars.contains(&(r, kind)) {
                return false;
            }
            seen.insert(usize::from(r));
        }
        for &(r, kind) in &joined.live_in_scalars {
            if seen.contains(usize::from(r)) {
                continue;
            }
            if !matches!(
                kind,
                ScalarSlotKind::Int | ScalarSlotKind::Float | ScalarSlotKind::Bool
            ) || head.written_regs.contains(&r)
            {
                return false;
            }
            scalars.push((r, kind));
        }
        joined.live_in_scalars = scalars;
        true
    }
}

// The head, bridge and tail passed the same address-independence test.
// Until the split only the head and the prefix can modify a scalar. In
// particular, a live-in later assigned by the tail still has its original
// value in the VM on the side exit. Keep that exact Value, including any
// wide-integer box. The normal exit and every fault keep their own rows.
fn omit_tail_only_stores(ops: &mut [VerifiedInstruction], side: usize, take: usize) {
    let (prefix, rest) = ops.split_at_mut(side);
    let (stubs, tail) = rest.split_at_mut(take - side);
    if tail
        .iter()
        .any(|op| op.branch_target.is_some_and(|(dst, _, _)| dst < take))
    {
        return;
    }
    let mut modified = RegisterSet::default();
    for op in prefix.iter().filter(|op| !op.deopt_to_tier0) {
        let reg = match &op.instr {
            I::Nop | I::Jmp { .. } | I::JmpIf { .. } | I::JmpNot { .. } | I::JmpCmp { .. } => {
                continue;
            }
            I::DropTyped { src, .. } => *src,
            other => {
                let Some(dst) = osr_instr_def(other) else {
                    return;
                };
                dst
            }
        };
        modified.insert(usize::from(reg.0));
    }
    let row = &mut stubs[0].in_slot_kinds;
    for op in tail.iter().filter(|op| !op.deopt_to_tier0) {
        if let Some(dst) = osr_instr_def(&op.instr) {
            let r = usize::from(dst.0);
            if !modified.contains(r)
                && matches!(
                    row[r],
                    ScalarSlotKind::Int | ScalarSlotKind::Float | ScalarSlotKind::Bool
                )
            {
                row[r] = ScalarSlotKind::Unknown;
            }
        }
    }
}

// A suppressed write of a wide Int could also suppress an allocation
// failure. A word unchanged on every normal path is already boxed in
// its own guest slot. A change confined to an early bailout remains
// observable through the original resume table.
fn infallible_boundary(head: &VerifiedOsrLoop) -> bool {
    let body = head.region.instructions.as_slice();
    let exit = body.len() - 1;
    let mut watch = RegisterSet::default();
    for &r in &head.written_regs {
        if body[exit].in_slot_kinds.get(usize::from(r)) == Some(&ScalarSlotKind::Int) {
            watch.insert(usize::from(r));
        }
    }
    if watch == RegisterSet::default() {
        return true;
    }
    let mut seen = List::from_elem(false, body.len());
    let mut work = List::new();
    for (n, i) in body.iter().enumerate() {
        if !i.deopt_to_tier0
            && osr_instr_def(&i.instr).is_some_and(|r| watch.contains(usize::from(r.0)))
        {
            seen[n] = true;
            work.push(n);
        }
    }
    while let Some(n) = work.pop() {
        if n == exit {
            return false;
        }
        let i = &body[n];
        if i.deopt_to_tier0 {
            continue;
        }
        let fall = (!matches!(i.instr, I::Jmp { .. })).then_some(n + 1);
        for t in fall.into_iter().chain(i.branch_target.map(|(t, _, _)| t)) {
            if !seen[t] {
                seen[t] = true;
                work.push(t);
            }
        }
    }
    true
}

fn read_only(loop_: &VerifiedOsrLoop, independent: &impl Fn(&I) -> bool) -> bool {
    let region = &loop_.region;
    !region.has_calls
        && !region.has_runtime_ops
        && loop_.exit_pcs.len() == 1
        && region.instructions[region.instructions.len() - 2].next_pc == loop_.exit_pcs[0]
        && !region.view_params.is_empty()
        && region.view_params.iter().all(|p| {
            !p.writable
                && matches!(
                    p.kind,
                    ViewKind::DynamicArray {
                        elem: ArrayElemKind::Int | ArrayElemKind::Float
                    }
                )
        })
        && region.instructions.iter().all(|i| {
            i.deopt_to_tier0
                || (independent(&i.instr)
                    && !matches!(
                        i.instr,
                        I::Call { .. }
                            | I::MemExtended { .. }
                            | I::TextExtended { .. }
                            | I::SetE { .. }
                            | I::SetF { .. }
                            | I::BinaryI {
                                op: BinaryIntOp::Div | BinaryIntOp::Mod,
                                ..
                            }
                    ))
        })
}

// Form the forward slice, without following allocations, calls or handlers.
// The fallthrough immediately after a conditional stays in the original VM.
// The existing verifier rechecks all remaining edges, including the target.
pub(super) fn propose(
    loops: &[VerifiedOsrLoop],
    decoded: &[(u32, u32, I)],
    allowed: impl Fn(&I) -> bool,
    independent: impl Fn(&I) -> bool,
    spans: &mut List<(usize, usize)>,
    guarded: &mut Map<usize, Span>,
) {
    let (mut prior, mut next_free) = (0, 0);
    let old = spans.len();
    'pairs: for pair in loops.windows(2) {
        let (a, b) = (&pair[0], &pair[1]);
        if a.region.view_params.is_empty() || a.region.view_params != b.region.view_params {
            continue;
        }
        let Some(start) = FullIndex::resolve(decoded, a.entry_pc.into()).map(FullIndex::get) else {
            continue;
        };
        let Some(tail) = FullIndex::resolve(decoded, b.entry_pc.into()).map(FullIndex::get) else {
            continue;
        };
        let end = tail + (b.region.instructions.len() - b.exit_pcs.len()) - 1;
        while prior < old && spans[prior].1 < start {
            prior += 1;
        }
        if start < next_free
            || (prior < old && spans[prior].0 <= end)
            || end - start >= MAX_JIT_INSTRUCTIONS
            || !read_only(a, &independent)
            || !read_only(b, &independent)
        {
            continue;
        }
        let Some(head_end) = FullIndex::resolve(decoded, a.exit_pcs[0].into()).map(FullIndex::get) else {
            continue;
        };
        let mut cursor = head_end;
        let mut branch = None;
        while cursor < tail {
            let (_, next, ref op) = decoded[cursor];
            if !allowed(op)
                || !independent(op)
                || matches!(op, I::LoadI{value,..} if !(crate::value::MIN_SMALL_INT..=crate::value::MAX_SMALL_INT).contains(value))
            {
                continue 'pairs;
            }
            if matches!(op, I::JmpIf { .. } | I::JmpNot { .. }) {
                let Some(taken) = branch_target(op, next)
                    .and_then(|addr| FullIndex::resolve(decoded, addr))
                    .map(FullIndex::get)
                else {
                    continue 'pairs;
                };
                if branch.is_some() || taken <= cursor + 1 || taken > tail {
                    continue 'pairs;
                }
                branch = Some(Span {
                    skip: cursor + 1,
                    take: taken,
                    head_end,
                    tail,
                });
                cursor = taken;
                continue;
            }
            // No trap, relocation, heap operation or implicit owner change.
            if !matches!(
                op,
                I::Nop
                    | I::LoadI { .. }
                    | I::LoadSmallI { .. }
                    | I::LoadF { .. }
                    | I::LoadTrue { .. }
                    | I::LoadFalse { .. }
                    | I::LoadUnit { .. }
                    | I::CmpI { .. }
                    | I::CmpF { .. }
                    | I::BinaryF { .. }
                    | I::Mov { .. }
                    | I::DropTyped {
                        type_ref: TypeRef::Concrete(TypeId::INT),
                        ..
                    }
            ) {
                continue 'pairs;
            }
            cursor += 1;
        }
        if let Some(span) = branch {
            spans.push((start, end));
            guarded.insert(start, span);
            next_free = end + 1;
        }
    }
}

// Install only the compact exit contract. The registers and owners themselves
// remain private to a single native invocation.
#[derive(Clone, Copy)]
pub(in crate::jit) struct Contract {
    pub(in crate::jit) normal: u32,
    pub(in crate::jit) side: u32,
    pub(in crate::jit) prefix_steps: u16,
    pub(in crate::jit) joined_steps: u16,
    pub(in crate::jit) retired: Option<Reg>,
}

impl Contract {
    pub(in crate::jit) fn link(long: &VerifiedOsrLoop, start: u32, tail: u32) -> Option<Self> {
        let code = &long.region;
        let &[normal] = long.exit_pcs.as_slice() else {
            return None;
        };
        let begin = *code.pc_to_index.get(&start)?;
        let end = *code.pc_to_index.get(&tail)?;
        let gap = code.instructions.as_slice().get(begin..end)?;
        let split = gap.iter().position(|i| i.branch_target.is_some())?;
        let (taken, _, false) = gap[split].branch_target? else {
            return None;
        };
        let take = taken.checked_sub(begin)?;
        let side = gap.get(split + 1)?.pc;
        if take <= split + 1 || !gap.get(split + 1..take)?.iter().all(|i| i.deopt_to_tier0) {
            return None;
        }
        let mut retired = None;
        let mut defined = RegisterSet::default();
        for (n, i) in gap.iter().enumerate() {
            if n > split && n < take {
                continue;
            }
            if i.deopt_resume_index(begin + n).is_some() {
                return None;
            }
            if let I::DropTyped {
                src,
                type_ref: ref ty,
            } = i.instr
            {
                if retired.is_some()
                    || n >= split
                    || !crate::drop_plan::has_trivial_cleanup(ty)
                    || i.in_slot_kinds.get(usize::from(src.0)) != Some(&ScalarSlotKind::Int)
                    || !defined.contains(usize::from(src.0))
                {
                    return None;
                }
                retired = Some(src);
            }
            // A copy of a wide integer could require a fallible
            // re-box at the next guard. Propagate small literal facts.
            let small = match i.instr {
                I::LoadSmallI { .. } | I::LoadI { .. } => true,
                I::Mov { src, .. } => match i.in_slot_kinds.get(usize::from(src.0))? {
                    ScalarSlotKind::Int if defined.contains(usize::from(src.0)) => true,
                    ScalarSlotKind::Float | ScalarSlotKind::Bool | ScalarSlotKind::Unit => false,
                    _ => return None,
                },
                _ => false,
            };
            if let Some(dst) = osr_instr_def(&i.instr) {
                if small {
                    defined.insert(usize::from(dst.0));
                } else {
                    defined.remove(usize::from(dst.0));
                }
            }
        }
        if let Some(r) = retired {
            // Reuse of the physical slot would make delayed retirement
            // overwrite a later value or change its observed generation.
            let drop = gap
                .iter()
                .position(|i| matches!(i.instr, I::DropTyped { .. }) && !i.deopt_to_tier0)?;
            for i in &code.instructions.as_slice()[begin + drop + 1..] {
                if i.deopt_to_tier0 {
                    continue;
                }
                let mut used = false;
                let dst = osr_instr_flow(&i.instr, |u| used |= u == r);
                if used
                    || dst == Some(r)
                    || matches!(i.instr,I::DropTyped{src,..} if src==r)
                {
                    return None;
                }
            }
        }
        // The ordinary unmetered route charges the bridge instructions
        // plus one dispatch for the second OSR entry, when reached.
        Some(Self {
            normal,
            side,
            prefix_steps: u16::try_from(split + 1).ok()?,
            joined_steps: u16::try_from(split + 1 + (gap.len() - take) + 1).ok()?,
            retired,
        })
    }
}
