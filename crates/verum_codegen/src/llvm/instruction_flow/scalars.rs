//! Numeric conversions see a value, not every lifetime of a VBC slot.
//! A later floating use (even through a move) must not reclassify the
//! result of an earlier integer operation at the same register number.
use super::InstructionFlow;
use crate::llvm::Result;
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    VbcModule,
    instruction::{BinaryIntOp, Instruction as I, Reg, UnaryIntOp},
    module::Constant,
    type_layout::{NumericRepresentation, numeric_representation_with},
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::llvm) enum ScalarClass {
    Integer,
    Float,
}

fn dynamic_source(op: &I) -> Maybe<Reg> {
    match op {
        I::CvtToI { src, .. }
        | I::CvtToF { src, .. }
        | I::UnaryI {
            op: UnaryIntOp::Neg | UnaryIntOp::Abs,
            src,
            ..
        } => Some(*src),
        _ => None,
    }
}

impl InstructionFlow {
    /// Record a class only when all paths prove it. Track just the sources
    /// of dynamic conversions, negations and absolute values, including
    /// copies and arithmetic that feed them.
    pub(in crate::llvm) fn scalar_inputs(
        &self,
        module: &VbcModule,
        body: &[I],
        words: &Set<Reg>,
    ) -> Result<Map<usize, ScalarClass>> {
        use ScalarClass::{Float, Integer};
        let mut inputs = Map::new();
        let mut needed: Set<_> = body.iter().filter_map(dynamic_source).collect();
        if needed.is_empty() {
            return Ok(inputs);
        }
        let mut sources: Map<Reg, List<Reg>> = Map::new();
        for op in body {
            if let I::Mov { dst, src }
            | I::UnaryI {
                op: UnaryIntOp::Neg | UnaryIntOp::Abs,
                dst,
                src,
            } = op
            {
                sources.entry(*dst).or_default().push(*src);
            } else if let I::BinaryI { dst, a, b, .. } = op {
                sources.entry(*dst).or_default().extend([*a, *b]);
            }
        }
        let mut pending: List<_> = needed.iter().copied().collect();
        while let Some(dst) = pending.pop() {
            if let Some(moves) = sources.get(&dst) {
                for &src in moves {
                    if needed.insert(src) {
                        pending.push(src);
                    }
                }
            }
        }
        let entry: Map<_, _> = words
            .iter()
            .filter(|r| needed.contains(*r))
            .map(|&r| (r, Integer))
            .collect();
        self.propagate(
            body,
            entry,
            &Map::new(),
            |block, classes| {
                for pc in block {
                    let op = &body[pc];
                    // Read before writing. An in-place conversion or a back
                    // edge can change the class seen at this instruction.
                    let input = match op {
                        // Generic floating arithmetic can use BinaryI as well.
                        // Only commit to a class shared by both input values.
                        I::BinaryI { dst, op, a, b } if needed.contains(dst) => {
                            match (classes.get(a), classes.get(b)) {
                                (Some(Integer), Some(Integer)) => Some(Integer),
                                (Some(Float), Some(Float))
                                    if !matches!(op, BinaryIntOp::UDiv | BinaryIntOp::UMod) =>
                                {
                                    Some(Float)
                                }
                                _ => None,
                            }
                        }
                        _ => dynamic_source(op).and_then(|src| classes.get(&src).copied()),
                    };
                    if let Some(class) = input {
                        inputs.insert(pc, class);
                    } else if dynamic_source(op).is_some() || matches!(op, I::BinaryI { .. }) {
                        inputs.remove(&pc);
                    }
                    let (dst, class) = match op {
                        I::Mov { dst, src }
                        | I::UnaryI {
                            op: UnaryIntOp::Neg | UnaryIntOp::Abs,
                            dst,
                            src,
                        } => (*dst, classes.get(src).copied()),
                        I::BinaryI { dst, .. } => (*dst, input),
                        I::LoadI { dst, .. }
                        | I::LoadSmallI { dst, .. }
                        | I::LoadTrue { dst }
                        | I::LoadFalse { dst }
                        | I::CmpI { dst, .. }
                        | I::CmpU { dst, .. }
                        | I::CmpF { dst, .. }
                        | I::Bitwise { dst, .. }
                        | I::CvtFI { dst, .. }
                        | I::CvtCI { dst, .. }
                        | I::CvtBI { dst, .. }
                        | I::CvtToI { dst, .. } => (*dst, Some(Integer)),
                        I::LoadF { dst, .. }
                        | I::BinaryF { dst, .. }
                        | I::UnaryF { dst, .. }
                        | I::CvtIF { dst, .. }
                        | I::CvtToF { dst, .. } => (*dst, Some(Float)),
                        I::LoadK { dst, const_id } => (
                            *dst,
                            match module.constants.get(*const_id as usize) {
                                Some(Constant::Int(_)) => Some(Integer),
                                Some(Constant::Float(_)) => Some(Float),
                                _ => None,
                            },
                        ),
                        I::ScalarBitcast { dst, target, .. }
                        | I::InitMemory {
                            dst,
                            type_ref: target,
                            ..
                        } => (
                            *dst,
                            match numeric_representation_with(target, |id| module.get_type(id)) {
                                Some(NumericRepresentation::Integer { bits: 1..=64, .. }) => {
                                    Some(Integer)
                                }
                                Some(NumericRepresentation::Float { .. }) => Some(Float),
                                _ => None,
                            },
                        ),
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
                        // Calls and unmodelled writes can modify exposed places.
                        _ => {
                            classes.clear();
                            continue;
                        }
                    };
                    if !needed.contains(&dst) {
                        continue;
                    }
                    if let Some(class) = class {
                        classes.insert(dst, class);
                    } else {
                        classes.remove(&dst);
                    }
                }
            },
            |previous, incoming| {
                let count = previous.len();
                previous.retain(|r, class| incoming.get(r) == Some(&*class));
                previous.len() != count
            },
        )?;
        Ok(inputs)
    }
}
