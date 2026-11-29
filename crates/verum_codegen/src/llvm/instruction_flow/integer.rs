//! A register's slot can hold i128 for the whole function even when the
//! particular value reaching an integer operation is an ordinary machine word.
use super::InstructionFlow;
use crate::llvm::Result;
use verum_common::{Map, Maybe, Set};
use verum_vbc::{
    VbcModule,
    encoding::decode_reg,
    instruction::{ArithSubOpcode, BitwiseOp, Instruction as I, Reg},
    module::Constant,
};

fn truncated_word(operands: &[u8]) -> Maybe<Reg> {
    let mut cursor = 0;
    let dst = decode_reg(operands, &mut cursor).ok()?;
    decode_reg(operands, &mut cursor).ok()?;
    matches!(&operands[cursor..], [1..=64]).then_some(dst)
}

impl InstructionFlow {
    pub(in crate::llvm) fn integer_word_inputs(
        &self,
        module: &VbcModule,
        body: &[I],
        entry: Set<Reg>,
        wide_slots: &Set<u16>,
    ) -> Result<Map<usize, [Maybe<Reg>; 2]>> {
        let mut inputs = Map::new();
        if wide_slots.is_empty() {
            return Ok(inputs);
        }
        self.propagate(
            body,
            entry,
            &Set::new(),
            |block, words| {
                for pc in block {
                    let op = &body[pc];
                    let reads = match op {
                        I::BinaryI { a, b, .. } | I::CmpI { a, b, .. } | I::CmpU { a, b, .. } => {
                            [Some(*a), Some(*b)]
                        }
                        I::UnaryI { src, .. }
                        | I::Bitwise {
                            op: BitwiseOp::Not,
                            a: src,
                            ..
                        } => [Some(*src), None],
                        I::Bitwise { a, b, .. } => [Some(*a), Some(*b)],
                        _ => [None; 2],
                    };
                    let narrow = reads
                        .map(|reg| reg.filter(|r| wide_slots.contains(&r.0) && words.contains(r)));
                    if narrow != [None; 2] {
                        inputs.insert(pc, narrow);
                    } else {
                        inputs.remove(&pc);
                    }
                    let (dst, word) = match op {
                        I::LoadI { dst, .. }
                        | I::LoadSmallI { dst, .. }
                        | I::LoadTrue { dst }
                        | I::LoadFalse { dst }
                        | I::TypeLayout { dst, .. }
                        | I::TypeIdentity { dst, .. }
                        | I::TypeResource { dst, .. }
                        | I::CmpI { dst, .. }
                        | I::CmpU { dst, .. }
                        | I::CmpF { dst, .. } => (*dst, true),
                        I::LoadK { dst, const_id } => (
                            *dst,
                            matches!(
                                module.constants.get(*const_id as usize),
                                Some(Constant::Int(_))
                            ),
                        ),
                        I::Mov { dst, src } => (*dst, words.contains(src)),
                        I::Bitwise {
                            op: BitwiseOp::Shl | BitwiseOp::Shr | BitwiseOp::Ushr,
                            dst,
                            a,
                            ..
                        } => (*dst, words.contains(a)),
                        I::BinaryI { dst, .. } | I::Bitwise { dst, .. } | I::UnaryI { dst, .. } => {
                            (
                                *dst,
                                reads.into_iter().flatten().all(|reg| words.contains(&reg)),
                            )
                        }
                        I::ArithExtended { sub_op, operands }
                            if ArithSubOpcode::from_byte(*sub_op)
                                == Some(ArithSubOpcode::IntTrunc) =>
                        {
                            let Some(dst) = truncated_word(operands) else {
                                words.clear();
                                continue;
                            };
                            (dst, true)
                        }
                        I::Nop
                        | I::Jmp { .. }
                        | I::JmpIf { .. }
                        | I::JmpNot { .. }
                        | I::JmpCmp { .. }
                        | I::Switch { .. }
                        | I::TryBegin { .. }
                        | I::TryEnd
                        | I::Ret { .. }
                        | I::RetV => continue,
                        // An unmodelled operation may write through an exposed place.
                        _ => {
                            words.clear();
                            continue;
                        }
                    };
                    if word {
                        words.insert(dst);
                    } else {
                        words.remove(&dst);
                    }
                }
            },
            |previous, incoming| {
                let count = previous.len();
                previous.retain(|r| incoming.contains(r));
                previous.len() != count
            },
        )?;
        Ok(inputs)
    }
}
