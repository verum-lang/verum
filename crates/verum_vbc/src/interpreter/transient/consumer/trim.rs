//! An immutable Text loan ends at its typed drop or before a consumer
//! requiring real storage. Unknown exits replay from the original producer.
//! The bounded plan records wire edges, never observations or guest addresses.
use super::{
    Body, FunctionId, I, List, Maybe, Reg, TextSubOpcode, TypeRef, VbcModule, Vocabulary,
    decode_instruction,
};
use crate::{
    TypeId,
    instruction::BinaryIntOp,
    value::{MAX_SMALL_INT, MIN_SMALL_INT, Value},
};

pub(in crate::interpreter) const WIDTH: usize = 64;
const LIMIT: usize = 128;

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
    Affix(Reg, Reg, Reg, bool),
    Jump(u16),
    Branch(Reg, bool, u16),
    Handler(u16),
    Drop(Reg, bool),
}

pub(in crate::interpreter) struct Program {
    pub dst: Reg,
    pub text: Reg,
    pub mode: Reg,
    pub steps: List<(Op, u16)>,
}

impl Program {
    pub(in crate::interpreter) fn lower(
        m: &VbcModule,
        id: FunctionId,
        operand: u32,
    ) -> Maybe<Self> {
        let f = m.get_function(id)?;
        if f.id != id
            || f.register_count as usize > WIDTH
            || f.bytecode_length > 4096
            || m.header.version_minor < crate::format::TEXT_SLICE_OPS_VERSION
        {
            return None;
        }
        let body = Body::read_with(m, f, Vocabulary::Append, None)?;
        let mut pc = operand.checked_sub(1)? as usize;
        let start = body.index(pc)? + 1;
        let I::TextExtended { sub_op, operands } = decode_instruction(body.wire, &mut pc).ok()?
        else {
            return None;
        };
        if sub_op != TextSubOpcode::Trim as u8 || body.steps.get(start)?.pc != pc {
            return None;
        }
        let [dst, text, mode] = crate::encoding::decode_text_ternary(&operands, "Trim").ok()?;
        // An older borrow can refer to a later value of the same slot.
        // Account for implicit method receivers as well as explicit Ref.
        if body
            .steps
            .iter()
            .any(|s| s.borrow == Some(dst) || s.receiver == Some(dst))
        {
            return None;
        }
        let count = (body.steps.len() - start).min(LIMIT);
        let mut steps = List::with_capacity(count);
        let mut has_drop = false;
        let mut possible = 1u64 << dst.0;
        for (i, step) in body.steps.iter().enumerate().skip(start).take(count) {
            let mut end = step.pc;
            let target = || {
                step.target
                    .and_then(|t| t.checked_sub(start))
                    .filter(|&j| j < count && j > i - start)
                    .map_or(u16::MAX, |j| j as u16)
            };
            let op = match decode_instruction(body.wire, &mut end).ok()? {
                I::Mov { dst, src } => {
                    if possible & (1u64 << src.0) != 0 {
                        possible |= 1u64 << dst.0;
                    }
                    Op::Move(dst, src)
                }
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
                I::TextExtended { sub_op, .. }
                    if sub_op == TextSubOpcode::HasPrefix as u8
                        || sub_op == TextSubOpcode::HasSuffix as u8 =>
                {
                    Op::Affix(
                        step.writes?,
                        step.reads[0]?,
                        step.reads[1]?,
                        sub_op == TextSubOpcode::HasPrefix as u8,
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
                I::Jmp { .. } => Op::Jump(target()),
                I::JmpIf { cond, .. } => Op::Branch(cond, true, target()),
                I::JmpNot { cond, .. } => Op::Branch(cond, false, target()),
                I::TryBegin { .. } => Op::Handler(body.steps.get(step.target?)?.pc as u16),
                I::DropTyped {
                    src,
                    type_ref: TypeRef::Concrete(TypeId::TEXT),
                } => {
                    let candidate = possible & (1u64 << src.0) != 0;
                    has_drop |= candidate;
                    // After a move the old producer word can outlive its owner.
                    // Include handlers and every backedge until the next write.
                    let dead = candidate
                        && src != dst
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
                    Op::Drop(src, dead)
                }
                _ => Op::Exit,
            };
            steps.push((op, end as u16));
        }
        has_drop.then_some(Self {
            dst,
            text,
            mode,
            steps,
        })
    }
}
