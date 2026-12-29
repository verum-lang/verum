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
        parameters: &Map<Reg, ScalarClass>,
    ) -> Result<Map<usize, ScalarClass>> {
        use ScalarClass::{Float, Integer};
        let mut inputs = Map::new();
        float_payloads(self, module, body, &mut inputs)?;
        let mut needed: Set<_> = body.iter().filter_map(dynamic_source).collect();
        // The parameter describes a variant, not its raw scalar bits. Track
        // the reaching variant separately until a projection reads it.
        if !parameters.is_empty() {
            needed.extend(body.iter().filter_map(|op| match op {
                I::BinaryI { dst, .. } => Some(*dst),
                I::GetVariantData {
                    variant, field: 0, ..
                } => Some(*variant),
                _ => None,
            }));
        }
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
        let mut variants = parameters.clone();
        variants.retain(|r, _| needed.contains(r));
        let floating_uses = std::mem::take(&mut inputs);
        self.propagate(
            body,
            (entry, variants),
            &(Map::new(), Map::new()),
            |block, (classes, variants)| {
                for pc in block {
                    let op = &body[pc];
                    // Read before writing. An in-place conversion or a back
                    // edge can change the class seen at this instruction.
                    let input = match op {
                        I::GetVariantData { variant, field, .. } => {
                            let declared = if *field == 0 {
                                variants.get(variant).copied()
                            } else {
                                None
                            };
                            declared.or_else(|| floating_uses.get(&pc).copied())
                        }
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
                    } else if dynamic_source(op).is_some()
                        || matches!(op, I::BinaryI { .. } | I::GetVariantData { .. })
                    {
                        inputs.remove(&pc);
                    }
                    if !variants.is_empty() {
                        let copy = match op {
                            I::Mov { dst, src } if needed.contains(dst) => {
                                variants.get(src).copied().map(|c| (*dst, c))
                            }
                            _ => None,
                        };
                        variants.retain(|r, _| !super::overwrites_register(op, *r));
                        if let Some((dst, class)) = copy {
                            variants.insert(dst, class);
                        }
                    }
                    let (dst, class) = match op {
                        I::GetVariantData { dst, .. } => (*dst, input),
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
            |(classes, variants), (incoming, incoming_variants)| {
                let count = classes.len() + variants.len();
                classes.retain(|r, class| incoming.get(r) == Some(&*class));
                variants.retain(|r, class| incoming_variants.get(r) == Some(&*class));
                classes.len() + variants.len() != count
            },
        )?;
        Ok(inputs)
    }
}

/// Recover a payload's floating interpretation from a use of that value.
/// Walk backwards from operands, never results. Recycled slots stop at
/// their reaching definitions, even across loop edges and chains of copies.
fn float_payloads(
    flow: &InstructionFlow,
    module: &VbcModule,
    body: &[I],
    inputs: &mut Map<usize, ScalarClass>,
) -> Result<()> {
    use super::Edges;
    if !body.iter().any(|op| matches!(op, I::GetVariantData { .. })) {
        return Ok(());
    }
    let mut pending = List::new();
    for (pc, op) in body.iter().enumerate() {
        if !flow.reachable[pc] {
            continue;
        }
        match op {
            I::BinaryF { a, b, .. } | I::CmpF { a, b, .. } | I::RemQuo { a, b, .. } => {
                pending.push((pc, *a));
                pending.push((pc, *b));
            }
            I::UnaryF { src, .. } | I::Exp10 { src, .. } | I::CvtFI { src, .. } => {
                pending.push((pc, *src));
            }
            I::ScalarBitcast { src, source, .. }
                if matches!(
                    numeric_representation_with(source, |id| module.get_type(id)),
                    Some(NumericRepresentation::Float { .. })
                ) =>
            {
                pending.push((pc, *src));
            }
            _ => {}
        }
    }
    if pending.is_empty() {
        return Ok(());
    }
    // Skip float registers which can never carry any extracted payload.
    // This coarse filter only prunes searches. It never proves a class.
    let mut candidates = Set::new();
    let mut copies: Map<Reg, List<Reg>> = Map::new();
    for op in body {
        match op {
            I::GetVariantData { dst, .. } => {
                candidates.insert(*dst);
            }
            I::Mov { dst, src } => copies.entry(*src).or_default().push(*dst),
            _ => {}
        }
    }
    let mut work: List<_> = candidates.iter().copied().collect();
    while let Some(src) = work.pop() {
        if let Some(destinations) = copies.get(&src) {
            for &dst in destinations {
                if candidates.insert(dst) {
                    work.push(dst);
                }
            }
        }
    }
    pending.retain(|(_, reg)| candidates.contains(reg));
    if pending.is_empty() {
        return Ok(());
    }
    // Fallthrough is implicit. Keep predecessor lists only for branches.
    let mut jumps: Map<usize, List<usize>> = Map::new();
    for (pc, op) in body.iter().enumerate() {
        if flow.reachable[pc] && !matches!(Edges::of(op), Edges::Next) {
            Edges::of(op).successors(pc, body.len(), |next| {
                if next < body.len() {
                    // Handler inputs are unknown, as in forward propagation.
                    if matches!(op, I::TryBegin { .. }) && next != pc + 1 {
                        return;
                    }
                    let origins = jumps.entry(next).or_default();
                    if origins.last() != Some(&pc) {
                        origins.push(pc);
                    }
                }
            })?;
        }
    }
    const MAX_STATES: usize = 262_144;
    let mut visited = Set::new();
    let mut remaining_edges = MAX_STATES * 4;
    while let Some((pc, live)) = pending.pop() {
        if !visited.insert((pc, live)) {
            continue;
        }
        if visited.len() > MAX_STATES {
            return Err(crate::llvm::LlvmLoweringError::unsupported(
                "native variant scalar analysis limit",
            ));
        }
        let fallthrough = pc
            .checked_sub(1)
            .filter(|&prev| flow.reachable[prev] && matches!(Edges::of(&body[prev]), Edges::Next));
        for prev in fallthrough
            .into_iter()
            .chain(jumps.get(&pc).into_iter().flatten().copied())
        {
            if remaining_edges == 0 {
                return Err(crate::llvm::LlvmLoweringError::unsupported(
                    "native variant scalar edge limit",
                ));
            }
            remaining_edges -= 1;
            match &body[prev] {
                I::GetVariantData { dst, .. } if *dst == live => {
                    inputs.insert(prev, ScalarClass::Float);
                }
                I::Mov { dst, src } if *dst == live => {
                    if candidates.contains(src) {
                        pending.push((prev, *src));
                    }
                }
                I::DropTyped { src, .. } | I::DropRef { src } if *src == live => {}
                op if super::overwrites_register(op, live) => {}
                _ => pending.push((prev, live)),
            }
        }
    }
    Ok(())
}

pub(in crate::llvm) fn payload_class(
    module: &VbcModule,
    ty: &verum_vbc::types::TypeRef,
) -> Maybe<ScalarClass> {
    match numeric_representation_with(ty, |id| module.get_type(id)) {
        Some(NumericRepresentation::Integer { bits: 1..=64, .. }) => Some(ScalarClass::Integer),
        Some(NumericRepresentation::Float { .. }) => Some(ScalarClass::Float),
        _ => None,
    }
}
