//! A register's slot can hold i128 for the whole function even when the
//! particular value reaching an integer operation is an ordinary machine word.
use super::InstructionFlow;
use crate::llvm::Result;
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    VbcModule,
    encoding::decode_reg,
    instruction::{ArithSubOpcode, BitwiseOp, CubicalSubOpcode, Instruction as I, Reg, TypeInspection},
    module::Constant,
};

fn truncated_word(operands: &[u8]) -> Maybe<Reg> {
    let mut cursor = 0;
    let dst = decode_reg(operands, &mut cursor).ok()?;
    decode_reg(operands, &mut cursor).ok()?;
    matches!(&operands[cursor..], [1..=64]).then_some(dst)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Width {
    Word,
    Wide,
    Either,
}

impl Width {
    fn union(self, other: Self) -> Self {
        if self == other { self } else { Self::Either }
    }

    fn arithmetic(self, other: Self) -> Self {
        match (self, other) {
            (Self::Wide, _) | (_, Self::Wide) => Self::Wide,
            (Self::Word, Self::Word) => Self::Word,
            _ => Self::Either,
        }
    }
}

#[derive(Clone, Copy, Default)]
pub(in crate::llvm) struct IntegerInputs {
    pub words: [Maybe<Reg>; 2],
    pub conditional: [Maybe<Reg>; 2],
}

impl IntegerInputs {
    pub fn has_condition(&self) -> bool {
        self.conditional != [None; 2]
    }
}

impl InstructionFlow {
    /// Physical width propagation alone. These edges do not transfer
    /// ownership or callable provenance to a constant path.
    pub(in crate::llvm) fn width_transfer(op: &I) -> Maybe<(Reg, Reg)> {
        match op {
            I::Mov { dst, src } => Some((*dst, *src)),
            I::CubicalExtended { sub_op, dst, args }
                if *sub_op == CubicalSubOpcode::PathRefl.to_byte() =>
            {
                let [point] = args.as_slice() else { return None };
                Some((*dst, *point))
            }
            _ => None,
        }
    }

    /// A width bit is needed only at an ambiguous input or on a move feeding it.
    pub(in crate::llvm) fn integer_width_flags(
        &self,
        body: &[I],
        inputs: &Map<usize, IntegerInputs>,
        wide_slots: &Set<u16>,
    ) -> List<Reg> {
        let mut required: Set<_> = inputs
            .values()
            .flat_map(|input| input.conditional.into_iter().flatten())
            .collect();
        if required.is_empty() {
            return List::new();
        }
        let mut sources: Map<Reg, List<Reg>> = Map::new();
        for (pc, op) in body.iter().enumerate() {
            if let Some((dst, src)) = Self::width_transfer(op)
                && self.reachable[pc]
                && wide_slots.contains(&src.0)
            {
                sources.entry(dst).or_default().push(src);
            }
        }
        let mut pending: List<_> = required.iter().copied().collect();
        while let Some(dst) = pending.pop() {
            if let Some(moves) = sources.get(&dst) {
                for &src in moves {
                    if required.insert(src) {
                        pending.push(src);
                    }
                }
            }
        }
        let mut ordered: List<_> = required.into_iter().collect();
        ordered.sort_unstable_by_key(|r| r.0);
        ordered
    }

    pub(in crate::llvm) fn integer_word_inputs(
        &self,
        module: &VbcModule,
        body: &[I],
        entry: Set<Reg>,
        wide_parameters: Set<Reg>,
        wide_slots: &Set<u16>,
    ) -> Result<Map<usize, IntegerInputs>> {
        let mut inputs = Map::new();
        if wide_slots.is_empty() {
            return Ok(inputs);
        }
        let entry: Map<_, _> = entry
            .into_iter()
            .map(|r| (r, Width::Word))
            .chain(wide_parameters.into_iter().map(|r| (r, Width::Wide)))
            .collect();
        self.propagate(
            body,
            entry,
            &Map::new(),
            |block, widths| {
                for pc in block {
                    let op = &body[pc];
                    let reads = match op {
                        I::CubicalExtended { sub_op, args, .. }
                            if *sub_op == CubicalSubOpcode::GlueEmpty.to_byte() =>
                        {
                            [args.get(1).copied(), None]
                        }
                        I::BinaryI { a, b, .. } | I::CmpI { a, b, .. } | I::CmpU { a, b, .. } => {
                            [Some(*a), Some(*b)]
                        }
                        I::UnaryI { src, .. }
                        | I::Bitwise {
                            op: BitwiseOp::Not | BitwiseOp::Shl | BitwiseOp::Shr | BitwiseOp::Ushr,
                            a: src,
                            ..
                        } => [Some(*src), None],
                        I::Bitwise { a, b, .. } => [Some(*a), Some(*b)],
                        _ => [None; 2],
                    };
                    let reaching = |width| {
                        reads.map(|reg| {
                            reg.filter(|r| {
                                wide_slots.contains(&r.0) && widths.get(r) == Some(&width)
                            })
                        })
                    };
                    let plan = IntegerInputs {
                        words: reaching(Width::Word),
                        conditional: reaching(Width::Either),
                    };
                    if plan.words != [None; 2] || plan.has_condition() {
                        inputs.insert(pc, plan);
                    } else {
                        inputs.remove(&pc);
                    }
                    let (dst, width) = match op {
                        I::CubicalExtended { sub_op, dst, .. }
                            if *sub_op == CubicalSubOpcode::Unglue.to_byte() =>
                        {
                            (*dst, Some(Width::Either))
                        }
                        I::CubicalExtended { sub_op, dst, .. }
                            if *sub_op == CubicalSubOpcode::GlueEmpty.to_byte() =>
                        {
                            (*dst, Some(Width::Word))
                        }
                        I::LoadI { dst, .. }
                        | I::LoadSmallI { dst, .. }
                        | I::LoadTrue { dst }
                        | I::LoadFalse { dst }
                        | I::TypeLayout { dst, .. }
                        | I::TypeIdentity { dst, .. }
                        | I::TypeResource { dst, .. }
                        | I::CmpI { dst, .. }
                        | I::CmpU { dst, .. }
                        | I::CmpF { dst, .. } => (*dst, Some(Width::Word)),
                        I::LoadK { dst, const_id } => (
                            *dst,
                            match module.constants.get(*const_id as usize) {
                                Some(Constant::Int(_)) => Some(Width::Word),
                                Some(Constant::Int128 { .. }) => Some(Width::Wide),
                                _ => None,
                            },
                        ),
                        I::DerefWideRef { dst, .. } => (*dst, Some(Width::Wide)),
                        I::ScalarBitcast { dst, target: type_ref, .. } |
                        I::InitMemory { dst, type_ref, .. } |
                        I::TypeInspect {
                            dst,
                            type_ref,
                            query: TypeInspection::Min | TypeInspection::Max,
                        } => {
                            let width = match verum_vbc::type_layout::numeric_representation_with(
                                type_ref,
                                |id| module.get_type(id),
                            ) {
                                Some(verum_vbc::type_layout::NumericRepresentation::Integer {
                                    bits: 128,
                                    ..
                                }) => Some(Width::Wide),
                                Some(verum_vbc::type_layout::NumericRepresentation::Integer {
                                    bits: 1..=64,
                                    ..
                                }) => Some(Width::Word),
                                _ => None,
                            };
                            (*dst, width)
                        }
                        I::UnaryI { dst, src, .. }
                        | I::Bitwise {
                            op: BitwiseOp::Not | BitwiseOp::Shl | BitwiseOp::Shr | BitwiseOp::Ushr,
                            dst,
                            a: src,
                            ..
                        } => (*dst, widths.get(src).copied()),
                        I::BinaryI { dst, a, b, .. } | I::Bitwise { dst, a, b, .. } => (
                            *dst,
                            widths
                                .get(a)
                                .zip(widths.get(b))
                                .map(|(a, b)| a.arithmetic(*b)),
                        ),
                        I::ArithExtended { sub_op, operands }
                            if ArithSubOpcode::from_byte(*sub_op)
                                == Some(ArithSubOpcode::IntTrunc) =>
                        {
                            let Some(dst) = truncated_word(operands) else {
                                widths.clear();
                                continue;
                            };
                            (dst, Some(Width::Word))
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
                        _ => {
                            let Some((dst, src)) = Self::width_transfer(op) else {
                                // An unmodelled operation may write through an exposed place.
                                widths.clear();
                                continue;
                            };
                            (dst, widths.get(&src).copied())
                        }
                    };
                    if let Some(width) = width {
                        widths.insert(dst, width);
                    } else {
                        widths.remove(&dst);
                    }
                }
            },
            |previous, incoming| {
                let count = previous.len();
                let mut changed = false;
                previous.retain(|r, width| {
                    let Some(other) = incoming.get(r) else {
                        return false;
                    };
                    let joined = width.union(*other);
                    changed |= *width != joined;
                    *width = joined;
                    true
                });
                changed || previous.len() != count
            },
        )?;
        Ok(inputs)
    }
}
