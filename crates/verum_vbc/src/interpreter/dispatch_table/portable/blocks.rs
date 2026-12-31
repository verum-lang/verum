//! Forward scalar versions inside straight-line pieces of a checked plan.
//! The original steps remain the authority for every partial execution.
use super::plan::{Literal, Op, Scalar, Slot, fits};
use crate::{
    instruction::{CompareOp, Opcode},
    jit::verify::{ArrayElemKind, VerifiedArrayViewParam, ViewKind},
    types::TypeId,
};
use verum_common::{List, Maybe};

pub(super) const LIMIT: usize = 64;
pub(super) const MIN_STEPS: usize = 2;

impl Op {
    // Array owners are pinned outside the scalar address space by Plan::lower.
    // Reads of an instruction precede its destination, including self-assignments.
    fn scalar_reads(self, mut read: impl FnMut(Slot)) {
        match self {
            Self::Exit
            | Self::Nop
            | Self::Load { .. }
            | Self::Jump { .. }
            | Self::Project { .. } => {}
            Self::Mov { src, .. }
            | Self::CloneTyped { src, .. }
            | Self::DropTyped { src, .. }
            | Self::UnaryI { src, .. }
            | Self::AbsF { src, .. }
            | Self::SqrtF64 { src, .. } => read(src),
            Self::Branch { cond, .. } => read(cond),
            Self::BinaryI { a, b, .. }
            | Self::BinaryF { a, b, .. }
            | Self::CmpF { a, b, .. }
            | Self::CmpI { a, b, .. }
            | Self::JmpCmp { a, b, .. } => {
                read(a);
                read(b);
            }
            Self::GetE { idx, .. } => read(idx),
            Self::ReadProjected { arr, idx, .. } => {
                read(arr);
                read(idx);
            }
            Self::SetE { idx, value, .. } => {
                read(idx);
                read(value);
            }
        }
    }

    /// These operations terminate a piece without becoming part of it.
    /// Use the very same boundary in the linker and on the execution path.
    #[inline(always)]
    pub(super) fn ends_piece(self) -> bool {
        matches!(
            self,
            Self::Exit
                | Self::Jump { .. }
                | Self::Branch { .. }
                | Self::JmpCmp { .. }
                | Self::SetE { .. }
                // MathExtended accounts for its input coercion exactly once.
                | Self::SqrtF64 { .. }
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Origin {
    Entry(Slot),
    Literal(u8),
    Result(u8),
    Unit,
}

// Flatten all operand classes into one address space at link time. Entry
// words survive until parallel assignment. Only results are scratch. The
// literal bank and Unit are invariant for a whole visit, across all stores.
pub(super) const RESULTS: usize = crate::jit::verify::MAX_JIT_REGISTERS as usize;
pub(super) const LITERALS: usize = RESULTS + LIMIT;
pub(super) const WORDS: usize = LITERALS + (u8::MAX as usize + 1) + 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Source(u16);

impl Source {
    pub(super) const UNIT: Self = Self((WORDS - 1) as u16);
    pub(super) fn entry(slot: Slot) -> Self {
        const { assert!(RESULTS == 256 && WORDS <= u16::MAX as usize) };
        Self(u16::from(slot.0))
    }
    pub(super) fn result(ip: u8) -> Self {
        debug_assert!(usize::from(ip) < LIMIT);
        Self(RESULTS as u16 + u16::from(ip))
    }
    pub(super) fn literal(id: u8) -> Self {
        Self(LITERALS as u16 + u16::from(id))
    }
    #[inline(always)]
    pub(super) fn index(self) -> usize {
        usize::from(self.0)
    }
    fn origin(self) -> Origin {
        let i = self.index();
        if i < RESULTS {
            Origin::Entry(Slot(i as u8))
        } else if i < LITERALS {
            Origin::Result((i - RESULTS) as u8)
        } else if self == Self::UNIT {
            Origin::Unit
        } else {
            Origin::Literal((i - LITERALS) as u8)
        }
    }
}

// Resolve the operation together with its versioned operands. A complete
// block can execute this stream without chasing the scalar replay tape.
// Guards validate forwarded words. They never define a Result source.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum ActionKind {
    BinaryI(Opcode),
    BinaryF(Opcode),
    AbsF,
    CmpF(CompareOp),
    UnaryI(Opcode),
    CmpI(Opcode),
    GetE { view: u8, owner: u8 },
    Project { view: u8, owner: u8 },
    ReadProjected(u8),
    CheckLiteral(u8),
    CheckClone(Scalar),
    CheckDropEntry { src: Slot, ty: Scalar },
    CheckDropValue(Scalar),
}

#[derive(Debug, Clone, Copy)]
pub(super) struct Action {
    pub(super) kind: ActionKind,
    // Index into the original steps, relative to the start of this block.
    pub(super) ip: u8,
    pub(super) a: Source,
    pub(super) b: Source,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct Output {
    pub(super) dst: Slot,
    pub(super) source: Source,
    pub(super) drops: u8,
}

#[derive(Clone, Copy)]
pub(super) struct Block<'a> {
    pub(super) len: usize,
    pub(super) actions: &'a [Action],
    pub(super) outputs: &'a [Output],
    pub(super) work: bool,
    pub(super) direct: usize,
    pub(super) deferred: usize,
    pub(super) dirty: &'a [u64; 4],
    pub(super) retirements: &'a [(Slot, u8)],
}

#[derive(Debug)]
struct Header {
    action: u16,
    output: u16,
    actions: u8,
    outputs: u8,
    len: u8,
    work: bool,
    direct: u8,
    deferred: u8,
    dirty: [u64; 4],
    first_drop: u16,
    drop_count: u8,
}

// Disjoint blocks emit at most one action and one output per input step.
// Keep the lookup, headers and both streams flat under the plan node cap.
#[derive(Default, Debug)]
pub(super) struct Blocks {
    at: Box<[u16]>,
    headers: Box<[Header]>,
    actions: Box<[Action]>,
    outputs: Box<[Output]>,
    retirements: Box<[(Slot, u8)]>,
    pub(super) recovery: Box<[(Slot, Source)]>,
}

impl Blocks {
    #[inline]
    pub(super) fn at(&self, index: usize) -> Maybe<Block<'_>> {
        let id = self.at.get(index)?.checked_sub(1)?;
        let h = &self.headers[usize::from(id)];
        let a = usize::from(h.action);
        let o = usize::from(h.output);
        Some(Block {
            len: usize::from(h.len),
            actions: &self.actions[a..a + usize::from(h.actions)],
            outputs: &self.outputs[o..o + usize::from(h.outputs)],
            work: h.work,
            direct: usize::from(h.direct),
            deferred: usize::from(h.deferred),
            dirty: &h.dirty,
            retirements: &self.retirements[usize::from(h.first_drop)..]
                [..usize::from(h.drop_count)],
        })
    }

    #[cold]
    pub(super) fn lower(
        steps: &[Op],
        literals: &[Literal],
        views: &[VerifiedArrayViewParam],
    ) -> Maybe<Self> {
        const { assert!(LIMIT <= u8::MAX as usize) };
        if steps.len() > u16::MAX as usize {
            return None;
        }
        let mut leaders = List::from_elem(false, steps.len());
        for op in steps {
            if let Op::Jump { target } | Op::Branch { target, .. } | Op::JmpCmp { target, .. } = *op
            {
                *leaders.get_mut(usize::from(target))? = true;
            }
        }
        let mut at = List::new();
        let mut headers = List::new();
        let mut actions = List::new();
        let mut outputs = List::new();
        let mut retirements = List::new();
        // Keep a defining instruction per projected slot. The piece start
        // invalidates all previous definitions without clearing the table.
        let mut projected = [None; crate::jit::verify::MAX_JIT_REGISTERS as usize];
        let mut start = 0;
        while start < steps.len() {
            let mut end = start;
            while end < steps.len() && end - start < LIMIT && (end == start || !leaders[end]) {
                if steps[end].ends_piece() {
                    break;
                }
                // Even a short or unlinked piece executes the scalar plan.
                // A read must see a local definition on every possible entry.
                let op = steps[end];
                if let Op::ReadProjected { arr, view, .. } = op {
                    let (at, id) = projected[usize::from(arr.0)]?;
                    if at < start || id != view {
                        return None;
                    }
                }
                if let Some(dst) = op.destination() {
                    projected[usize::from(dst.0)] = match op {
                        Op::Project { view, .. } => Some((end, view)),
                        _ => None,
                    };
                }
                end += 1;
            }
            if end - start >= MIN_STEPS {
                let piece = Piece {
                    code: &steps[start..end],
                    literals,
                    views,
                };
                let a = actions.len();
                let o = outputs.len();
                if let Some(h) = piece.link(&mut actions, &mut outputs, &mut retirements) {
                    if at.is_empty() {
                        at.resize(steps.len(), 0u16);
                    }
                    headers.push(h);
                    at[start] = headers.len() as u16;
                } else {
                    actions.truncate(a);
                    outputs.truncate(o);
                }
            }
            start = end.max(start + 1);
        }
        let mut blocks = Self {
            at: at.into_boxed_slice(),
            headers: headers.into_boxed_slice(),
            actions: actions.into_boxed_slice(),
            outputs: outputs.into_boxed_slice(),
            retirements: retirements.into_boxed_slice(),
            recovery: Box::default(),
        };
        blocks.plan_recovery(steps);
        Some(blocks)
    }

    // A full piece never needs an incoming word if every read is dominated
    // by a local write. Require this at EVERY possible entry and one stable
    // source for the destination on ALL incoming paths. A missing definition
    // leaves the old dirty bit unchanged. Never carry a scratch result.
    fn plan_recovery(&mut self, steps: &[Op]) {
        if self.headers.is_empty() {
            return;
        }
        let mut blocked = [false; RESULTS];
        let mut written = [false; RESULTS];
        let mut recipe = [None; RESULTS];
        let mut start = 0;
        while start < steps.len() {
            let piece = self.at(start);
            let len = piece.map_or(1, |b| b.len);
            let mut defined = [0u64; 4];
            for &op in &steps[start..start + len] {
                op.scalar_reads(|slot| {
                    let i = usize::from(slot.0);
                    blocked[i] |= defined[i / 64] & (1 << (i % 64)) == 0;
                });
                if let Some(dst) = op.destination() {
                    let i = usize::from(dst.0);
                    defined[i / 64] |= 1 << (i % 64);
                    written[i] = true;
                    blocked[i] |= piece.is_none();
                }
            }
            if let Some(block) = piece {
                for out in block.outputs {
                    let i = usize::from(out.dst.0);
                    blocked[i] |= recipe[i].is_some_and(|prior| prior != out.source);
                    recipe[i] = Some(out.source);
                }
            }
            start += len;
        }

        let mut recovery = List::new();
        for (i, source) in recipe.into_iter().enumerate() {
            let Some(source) = source else { continue };
            blocked[i] |= match source.origin() {
                Origin::Result(_) => true,
                Origin::Entry(slot) => written[usize::from(slot.0)],
                Origin::Unit | Origin::Literal(_) => false,
            };
            if !blocked[i] {
                recovery.push((Slot(i as u8), source));
            }
        }
        if recovery.is_empty() {
            return;
        }
        self.recovery = recovery.into_boxed_slice();
        for h in &mut self.headers {
            let start = usize::from(h.output);
            let direct = &mut self.outputs[start..start + usize::from(h.direct)];
            // These destinations have no entry readers. Their sources cannot
            // be destinations, either. Move them ahead of all other writes,
            // preserving the parallel assignment order even on eager replay.
            direct.sort_by_key(|out| blocked[usize::from(out.dst.0)]);
            h.deferred = direct.partition_point(|out| !blocked[usize::from(out.dst.0)]) as u8;
        }
    }
}

struct Piece<'a> {
    code: &'a [Op],
    literals: &'a [Literal],
    views: &'a [VerifiedArrayViewParam],
}

// Each destination appears once after forwarding. An Entry source must be
// read before the output that replaces it. Ignore self reads, but count
// every other reader, including duplicates of the same entry word.
fn order_outputs(outputs: &mut [Output]) -> usize {
    let mut readers = [0u8; u8::MAX as usize + 1];
    let dependency = |out: &Output| match out.source.origin() {
        Origin::Entry(src) if src != out.dst => Some(usize::from(src.0)),
        _ => None,
    };
    for src in outputs.iter().filter_map(dependency) {
        readers[src] += 1;
    }
    for i in 0..outputs.len() {
        let Some(next) = outputs[i..]
            .iter()
            .position(|out| readers[usize::from(out.dst.0)] == 0)
        else {
            // Each remaining destination has a reader in this suffix.
            // With at most one dependency per output, every remaining
            // source must therefore name another destination in the suffix.
            return i;
        };
        outputs.swap(i, i + next);
        if let Some(src) = dependency(&outputs[i]) {
            readers[src] -= 1;
        }
    }
    outputs.len()
}

impl Piece<'_> {
    // The native verifier treats trivial drops as no-ops. Its incoming
    // kind alone cannot justify a copy after a portable slot retirement.
    fn fits(&self, src: Source, ty: TypeId, prior: &[Action]) -> bool {
        match src.origin() {
            Origin::Entry(_) => prior
                .iter()
                .any(|a| a.a == src && matches!(a.kind, ActionKind::CheckClone(t) if t.id() == ty)),
            Origin::Literal(i) => fits(self.literals[usize::from(i)].value, ty),
            Origin::Result(ip) => match self.code[usize::from(ip)] {
                Op::BinaryI { .. } | Op::UnaryI { .. } => ty == TypeId::INT,
                Op::BinaryF { .. } | Op::AbsF { .. } => ty == TypeId::FLOAT,
                Op::CmpI { .. } | Op::CmpF { .. } => ty == TypeId::BOOL,
                Op::GetE { view, .. } | Op::ReadProjected { view, .. } => {
                    match self.views[usize::from(view)].kind {
                        ViewKind::DynamicArray { elem }
                        | ViewKind::RecordFieldArray { elem, .. } => match elem {
                            ArrayElemKind::Int => ty == TypeId::INT,
                            ArrayElemKind::Float => ty == TypeId::FLOAT,
                        },
                        _ => false,
                    }
                }
                _ => false,
            },
            Origin::Unit => ty == TypeId::UNIT,
        }
    }

    fn link(
        &self,
        actions: &mut List<Action>,
        outputs: &mut List<Output>,
        retirements: &mut List<(Slot, u8)>,
    ) -> Maybe<Header> {
        let action = actions.len();
        let output = outputs.len();
        let mut work = false;
        for (i, &op) in self.code.iter().enumerate() {
            let ip = i as u8;
            let prior = &actions.as_slice()[action..];
            let read = |r| {
                outputs.as_slice()[output..]
                    .iter()
                    .find(|o| o.dst == r)
                    .map_or(Source::entry(r), |o| o.source)
            };
            let unary = |kind, a| Action {
                kind,
                ip,
                a,
                b: Source::UNIT,
            };
            let binary = |kind, a, b| Action { kind, ip, a, b };
            let result = Source::result(ip);
            // A piece has one entry, no calls, stores or publications and
            // immutable view owners. Keep the first guard in wire order.
            // Its result survives even if its destination gets overwritten.
            // Compare resolved sources, including the actual field handle
            // and the index version, never just the register numbers.
            let reuse = |dst, kind, a, b| match prior
                .iter()
                .find(|p| p.kind == kind && p.a == a && p.b == b)
            {
                Some(p) => (dst, Source::result(p.ip), None),
                None => (dst, result, Some(binary(kind, a, b))),
            };
            // Resolve all operands before changing their destination. A
            // source may denote an older version of the same physical slot.
            let (dst, source, emit) = match op {
                Op::Nop => continue,
                Op::Mov { dst, src } => (dst, read(src), None),
                Op::Load { dst, literal } => {
                    // The ordinary step retains its full u16 pool index.
                    // A wide reference disqualifies only the containing piece.
                    let compact = u8::try_from(literal).ok()?;
                    let value = self.literals.get(usize::from(literal))?;
                    // Keep each distinct cache guard, even for a dead load.
                    let same = self.code[..i].iter().find_map(|step| {
                        let Op::Load {
                            literal: earlier, ..
                        } = *step
                        else {
                            return None;
                        };
                        let old = self.literals[usize::from(earlier)];
                        (old.const_id == value.const_id
                            && old.value.to_bits() == value.value.to_bits())
                        .then_some(u8::try_from(earlier).ok()?)
                    });
                    let source = Source::literal(same.unwrap_or(compact));
                    let check = value.const_id.is_some() && same.is_none();
                    (
                        dst,
                        source,
                        check.then(|| unary(ActionKind::CheckLiteral(compact), source)),
                    )
                }
                Op::CloneTyped { dst, src, ty } => {
                    work = true;
                    let a = read(src);
                    (
                        dst,
                        a,
                        (!self.fits(a, ty.id(), prior))
                            .then(|| unary(ActionKind::CheckClone(ty), a)),
                    )
                }
                Op::DropTyped { src, ty } => {
                    work = true;
                    let a = read(src);
                    // A clean drop-only register may never have been seeded.
                    let guard = if a == Source::entry(src) {
                        Some(ActionKind::CheckDropEntry { src, ty })
                    } else if a != Source::UNIT && !self.fits(a, ty.id(), prior) {
                        Some(ActionKind::CheckDropValue(ty))
                    } else {
                        None
                    };
                    (src, Source::UNIT, guard.map(|kind| unary(kind, a)))
                }
                Op::BinaryI { op, dst, a, b } => {
                    reuse(dst, ActionKind::BinaryI(op), read(a), read(b))
                }
                Op::BinaryF { op, dst, a, b } => (
                    dst,
                    result,
                    Some(binary(ActionKind::BinaryF(op), read(a), read(b))),
                ),
                Op::AbsF { dst, src } => (dst, result, Some(unary(ActionKind::AbsF, read(src)))),
                Op::CmpF { op, dst, a, b } => (
                    dst,
                    result,
                    Some(binary(ActionKind::CmpF(op), read(a), read(b))),
                ),
                Op::CmpI { op, dst, a, b } => (
                    dst,
                    result,
                    Some(binary(ActionKind::CmpI(op), read(a), read(b))),
                ),
                Op::UnaryI { op, dst, src } => {
                    (dst, result, Some(unary(ActionKind::UnaryI(op), read(src))))
                }
                Op::Project { dst, obj, view } => {
                    let owner = u8::try_from(obj.0).ok()?;
                    reuse(
                        dst,
                        ActionKind::Project { view, owner },
                        Source::UNIT,
                        Source::UNIT,
                    )
                }
                Op::ReadProjected {
                    dst,
                    arr,
                    idx,
                    view,
                } => reuse(dst, ActionKind::ReadProjected(view), read(arr), read(idx)),
                Op::GetE {
                    dst,
                    idx,
                    view,
                    arr,
                } => {
                    self.views.get(usize::from(view))?;
                    let owner = u8::try_from(arr.0).ok()?;
                    (
                        dst,
                        result,
                        Some(unary(ActionKind::GetE { view, owner }, read(idx))),
                    )
                }
                Op::Jump { .. }
                | Op::Branch { .. }
                | Op::JmpCmp { .. }
                | Op::SetE { .. }
                | Op::SqrtF64 { .. }
                | Op::Exit => return None,
            };
            if let Some(step) = emit {
                actions.push(step);
            }
            let drops = u8::from(matches!(op, Op::DropTyped { .. }));
            if let Some(out) = outputs.as_mut_slice()[output..]
                .iter_mut()
                .find(|o| o.dst == dst)
            {
                out.source = source;
                out.drops += drops;
            } else {
                outputs.push(Output { dst, source, drops });
            }
        }
        let count = actions.len() - action;
        if count == self.code.len() || outputs.len() == output {
            return None;
        }
        let writes = &mut outputs.as_mut_slice()[output..];
        let direct = order_outputs(writes);
        // Only cycles of entry words may reuse result scratch during commit.
        if writes[direct..]
            .iter()
            .any(|o| !matches!(o.source.origin(), Origin::Entry(_)))
        {
            return None;
        }
        let mut dirty = [0; 4];
        let first_drop = retirements.len();
        for out in writes.iter() {
            let dst = usize::from(out.dst.0);
            dirty[dst / 64] |= 1 << (dst % 64);
            if out.drops != 0 {
                retirements.push((out.dst, out.drops));
            }
        }
        Some(Header {
            action: action as u16,
            output: output as u16,
            actions: count as u8,
            outputs: writes.len() as u8,
            direct: direct as u8,
            deferred: 0,
            dirty,
            first_drop: first_drop as u16,
            drop_count: (retirements.len() - first_drop) as u8,
            len: self.code.len() as u8,
            work,
        })
    }
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/portable_blocks.rs"]
mod tests;
