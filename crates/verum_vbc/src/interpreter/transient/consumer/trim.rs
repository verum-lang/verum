//! An immutable Text loan ends at its typed drop or before a consumer
//! requiring real storage. Unknown exits replay from the original producer.
//! The bounded plan records wire edges, never observations or guest addresses.
use super::{Body, FunctionId, I, List, Maybe, Reg, TextSubOpcode, TypeRef, VbcModule, Vocabulary};
use crate::{
    TypeId,
    instruction::BinaryIntOp,
    value::{MAX_SMALL_INT, MIN_SMALL_INT, Value},
};

pub(in crate::interpreter) const WIDTH: usize = 64;
pub(in crate::interpreter) const SITES: usize = 32;
pub(in crate::interpreter) const LIMIT: usize = u128::BITS as usize;

#[derive(Clone, Copy)]
pub(in crate::interpreter) enum Op {
    Exit,
    // The boundary itself stays on the ordinary interpreter path.
    PublishBefore { pc: u16, cloned: Maybe<Reg> },
    Move(Reg, Reg),
    Load(Reg, Value),
    Literal(Reg, u32),
    Add(Reg, Reg, Reg),
    Eq(Reg, Reg, Reg),
    Not(Reg, Reg),
    TextTest(Reg, Reg, Reg, TextSubOpcode),
    ByteLen(Reg, Reg),
    Jump(u16),
    Branch(Reg, bool, u16),
    Handler(u16),
    Drop(Reg, bool),
}

pub(in crate::interpreter) struct Program {
    pub dst: Reg,
    pub text: Reg,
    pub mode: Reg,
    pub steps: verum_common::Heap<[(Op, u16)]>,
}

/// Only wire-local facts survive admission. Each key is the exact address
/// *after* the opcode, matching the dispatcher's PC convention.
pub(in crate::interpreter) struct Group {
    plans: verum_common::Heap<[(u32, Program)]>,
}

struct Site {
    operand: u32,
    end: usize,
    first: usize,
    dst: Reg,
    text: Reg,
    mode: Reg,
}

impl Group {
    pub(in crate::interpreter) fn len(&self) -> usize {
        self.plans.len()
    }

    pub(in crate::interpreter) fn at(&self, operand: u32) -> Maybe<&Program> {
        let pos = self.plans.binary_search_by_key(&operand, |p| p.0).ok()?;
        Some(&self.plans[pos].1)
    }

    /// Decode only when the first Trim actually executes. Gather overlapping
    /// windows once, including a barrier for each nested Trim. Do not retain
    /// instructions from unrelated stretches of the body.
    pub(in crate::interpreter) fn lower(
        m: &VbcModule,
        id: FunctionId,
        requested: u32,
        available: usize,
    ) -> Maybe<Self> {
        if !(1..=SITES).contains(&available) {
            return None;
        }
        let f = m.get_function(id)?;
        if f.id != id
            || f.register_count as usize > WIDTH
            || f.bytecode_length > 4096
            || m.header.version_minor < crate::format::TEXT_SLICE_OPS_VERSION
        {
            return None;
        }
        let mut sites = List::new();
        let mut remaining = 0;
        let mut borrowed = 0u64;
        let mut steps = List::new();
        let mut capture = |instruction: &I, step: &super::Step, end: usize| {
            // A previous loan can outlive a write to its slot. Include
            // receivers and Ref anywhere in the body, even past LIMIT.
            for r in [step.borrow, step.receiver].into_iter().flatten() {
                borrowed |= 1u64.checked_shl(u32::from(r.0))?;
            }
            let trim = matches!(instruction, I::TextExtended { sub_op, .. }
                if *sub_op == TextSubOpcode::Trim as u8);
            if remaining != 0 {
                remaining -= 1;
                let op = match *instruction {
                    I::Mov { dst, src } => Op::Move(dst, src),
                    I::LoadI { dst, value } if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&value) => {
                        Op::Load(dst, Value::from_i64(value))
                    }
                    I::LoadUnit { dst } => Op::Load(dst, Value::unit()),
                    I::LoadK { dst, const_id } => Op::Literal(dst, const_id),
                    I::BinaryI {
                        op: BinaryIntOp::Add,
                        dst,
                        a,
                        b,
                    } => Op::Add(dst, a, b),
                    I::CmpG {
                        eq: true,
                        protocol_id: 0,
                        dst,
                        a,
                        b,
                    } => Op::Eq(dst, a, b),
                    I::Not { dst, src } => Op::Not(dst, src),
                    I::TextExtended { sub_op, .. } if sub_op == TextSubOpcode::ByteLen as u8 => {
                        Op::ByteLen(step.writes?, step.reads[0]?)
                    }
                    I::TextExtended { sub_op, .. }
                        if sub_op == TextSubOpcode::HasPrefix as u8
                            || sub_op == TextSubOpcode::HasSuffix as u8
                            || (sub_op == TextSubOpcode::Eq as u8
                                && m.header.version_minor
                                    >= crate::format::TEXT_EQ_CMP_OPS_VERSION) =>
                    {
                        Op::TextTest(
                            step.writes?,
                            step.reads[0]?,
                            step.reads[1]?,
                            TextSubOpcode::from_byte(sub_op)?,
                        )
                    }
                    I::CloneTyped {
                        src,
                        type_ref: TypeRef::Concrete(TypeId::TEXT),
                        ..
                    } => Op::PublishBefore {
                        pc: step.pc as u16,
                        cloned: Some(src),
                    },
                    I::TextExtended { sub_op, .. }
                        if matches!(
                            TextSubOpcode::from_byte(sub_op),
                            Some(TextSubOpcode::IntToText | TextSubOpcode::FloatToText)
                        ) =>
                    {
                        Op::PublishBefore {
                            pc: step.pc as u16,
                            cloned: None,
                        }
                    }
                    // Forward indices become available after boundary validation.
                    I::Jmp { .. } => Op::Jump(u16::MAX),
                    I::JmpIf { cond, .. } => Op::Branch(cond, true, u16::MAX),
                    I::JmpNot { cond, .. } => Op::Branch(cond, false, u16::MAX),
                    I::TryBegin { .. } => Op::Handler(step.target?.try_into().ok()?),
                    I::DropTyped {
                        src,
                        type_ref: TypeRef::Concrete(TypeId::TEXT),
                    } => Op::Drop(src, false),
                    _ => Op::Exit,
                };
                steps.push((op, end.try_into().ok()?));
            }
            if trim {
                let operand = u32::try_from(step.pc).ok()?.checked_add(1)?;
                if sites.len() == available {
                    // A late first visit wins over speculative earlier sites.
                    if operand != requested {
                        return Some(());
                    }
                    let _ = sites.pop();
                }
                sites.push(Site {
                    operand,
                    end,
                    first: steps.len(),
                    dst: step.writes?,
                    text: step.reads[0]?,
                    mode: step.reads[1]?,
                });
                remaining = LIMIT;
            }
            Some(())
        };
        let body = Body::read_with(m, f, Vocabulary::Append, Some(&mut capture))?;
        let mut plans = List::new();
        let single = sites.len() == 1;
        for site in sites {
            if borrowed & (1u64 << site.dst.0) != 0 {
                continue;
            }
            let start = body.index(site.operand.checked_sub(1)? as usize)? + 1;
            let count = (body.steps.len() - start).min(LIMIT);
            if body.steps.get(start)?.pc != site.end {
                return None;
            }
            // Inspect borrowed operations before allocating a site plan.
            // Ineligible and unreachable consumers never copy a window.
            let window = steps
                .as_slice()
                .get(site.first..site.first.checked_add(count)?)?;
            let Some((keep, drops)) = site.consumers(&body, start, window) else {
                continue;
            };
            let program = if single && site.first == 0 {
                steps.truncate(keep);
                std::mem::take(&mut steps)
            } else {
                List::from(&window[..keep])
            };
            let plan = site.plan(&body, start, drops, program.into_boxed_slice());
            plans.push((site.operand, plan));
        }
        (!plans.is_empty()).then(|| Self {
            plans: plans.into_boxed_slice(),
        })
    }
}

fn forward(body: &Body<'_>, start: usize, index: usize, count: usize) -> Maybe<usize> {
    body.steps[start + index]
        .target
        .and_then(|t| t.checked_sub(start))
        .filter(|&j| j < count && j > index)
}

impl Site {
    // Forward-only execution needs one bit per instruction. The mask of
    // possible aliases overapproximates all paths, never grants a loan.
    // A Clone can publish before a later lexical drop, so retain that
    // independent drop requirement even beyond the last executable step.
    fn consumers(
        &self,
        body: &Body<'_>,
        start: usize,
        window: &[(Op, u16)],
    ) -> Maybe<(usize, u128)> {
        let mut reachable = 1u128;
        let mut possible = 1u64 << self.dst.0;
        let mut drops = 0u128;
        let mut tested = false;
        let mut keep = 0;
        for (index, &(op, _)) in window.iter().enumerate() {
            let here = 1u128 << index;
            if let Op::Move(to, src) = op
                && possible & (1u64 << src.0) != 0
            {
                possible |= 1u64 << to.0;
            }
            let alias = |r: Reg| possible & (1u64 << r.0) != 0;
            if let Op::Drop(src, _) = op
                && alias(src)
            {
                drops |= here;
            }
            if reachable & here == 0 {
                continue;
            }
            match op {
                Op::Exit => continue,
                Op::PublishBefore { cloned, .. } => {
                    if tested && cloned.is_none_or(alias) {
                        keep = index + 1;
                    }
                    continue;
                }
                Op::ByteLen(_, src) if alias(src) => tested = true,
                Op::TextTest(_, left, right, test)
                    if alias(left) || test == TextSubOpcode::Eq && alias(right) =>
                {
                    tested = true
                }
                Op::Drop(_, _) if drops & here != 0 => keep = index + 1,
                Op::Jump(_) | Op::Branch(..) => {
                    if let Some(j) = forward(body, start, index, window.len()) {
                        reachable |= 1u128 << j;
                    }
                    if matches!(op, Op::Jump(_)) {
                        continue;
                    }
                }
                _ => {}
            }
            reachable |= here << 1;
        }
        (drops != 0 && keep != 0).then_some((keep, reachable & drops))
    }

    // Keep relative branch targets and exceptional liveness private to
    // this producer. No retained padding follows the last possible exit.
    fn plan(
        &self,
        body: &Body<'_>,
        start: usize,
        drops: u128,
        mut steps: verum_common::Heap<[(Op, u16)]>,
    ) -> Program {
        let dst = self.dst;
        let count = steps.len();
        for (index, (op, _)) in steps.iter_mut().enumerate() {
            let i = start + index;
            match op {
                Op::Jump(target) | Op::Branch(_, _, target) => {
                    *target = forward(body, start, index, count).map_or(u16::MAX, |j| j as u16);
                }
                Op::Drop(src, dead) => {
                    let candidate = drops & (1u128 << index) != 0;
                    // After a move the old producer word can outlive its owner.
                    // Include handlers and every backedge until the next write.
                    *dead = candidate
                        && *src != dst
                        && body
                            .walk(i + 1, None, |next| {
                                if next.operand(dst)
                                    || next.receiver == Some(dst)
                                    || next.borrow == Some(dst)
                                    || next.args.is_some_and(|a| a.start == dst)
                                {
                                    return None;
                                }
                                Some(next.writes != Some(dst))
                            })
                            .is_some();
                }
                _ => {}
            }
        }
        Program {
            dst,
            text: self.text,
            mode: self.mode,
            steps,
        }
    }
}
