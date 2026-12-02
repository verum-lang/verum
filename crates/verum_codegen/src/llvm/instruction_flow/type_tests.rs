//! Runtime type identity for values whose native representation erases their VBC tag.
//! A join of different known producers carries the selected tag through the same
//! control flow as the value. An unclassified producer never authorizes a type test.
use super::InstructionFlow;
use crate::llvm::{
    context::FunctionContext,
    error::{BuildExt, LlvmLoweringError, Result},
};
use verum_common::{List, Map, Set};
use verum_llvm::values::PointerValue;
use verum_vbc::{ConstId, Instruction, Reg, TypeId, VbcModule, module::Constant};

const NO_TYPE: u64 = u64::MAX;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Identity {
    Exact(u64),
    Varies,
}

#[derive(Clone, Copy)]
enum Assignment {
    Tag(Reg, u64),
    Move(Reg, Reg),
    Forget(Reg),
    Preserve,
    Invalidate,
}

impl Assignment {
    fn for_instruction(module: &VbcModule, op: &Instruction) -> Self {
        use Instruction as I;
        let typed = |dst, id: TypeId| Self::Tag(dst, u64::from(id.0));
        match op {
            I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::IsType { dst, .. }
            | I::Not { dst, .. }
            | I::CmpI { dst, .. }
            | I::CmpU { dst, .. }
            | I::CmpF { dst, .. }
            | I::IsVar { dst, .. } => typed(*dst, TypeId::BOOL),
            I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } => typed(*dst, TypeId::INT),
            I::LoadF { dst, .. } => typed(*dst, TypeId::FLOAT),
            I::LoadUnit { dst } => typed(*dst, TypeId::UNIT),
            I::LoadNil { dst } => Self::Tag(*dst, NO_TYPE),
            I::LoadK { dst, const_id } => match module.get_constant(ConstId(*const_id)) {
                Some(Constant::Int(_) | Constant::Int128 { .. }) => typed(*dst, TypeId::INT),
                Some(Constant::Float(_)) => typed(*dst, TypeId::FLOAT),
                Some(Constant::String(_)) => typed(*dst, TypeId::TEXT),
                _ => Self::Forget(*dst),
            },
            I::New { dst, type_id, .. }
            | I::NewG { dst, type_id, .. }
            | I::MakeVariantTyped { dst, type_id, .. } => Self::Tag(*dst, u64::from(*type_id)),
            I::Mov { dst, src } => Self::Move(*dst, *src),
            I::SetF { .. }
            | I::SetVariantData { .. }
            | I::Nop
            | I::Jmp { .. }
            | I::JmpIf { .. }
            | I::JmpNot { .. }
            | I::JmpCmp { .. }
            | I::Switch { .. }
            | I::TryBegin { .. }
            | I::TryEnd
            | I::Ret { .. }
            | I::RetV => Self::Preserve,
            // A call, reference store or unknown operation can replace a local
            // through an alias. A later concrete definition can establish a new tag.
            _ => Self::Invalidate,
        }
    }

    fn apply(self, values: &mut Map<Reg, Identity>) {
        match self {
            Self::Tag(dst, tag) => {
                values.insert(dst, Identity::Exact(tag));
            }
            Self::Move(dst, src) => {
                let prior = values.get(&src).copied();
                values.remove(&dst);
                if let Some(tag) = prior {
                    values.insert(dst, tag);
                }
            }
            Self::Forget(dst) => {
                values.remove(&dst);
            }
            Self::Invalidate => values.clear(),
            Self::Preserve => {}
        }
    }
}

#[derive(Default)]
pub(in crate::llvm::vbc_lowering) struct TypeTests<'ctx> {
    inputs: Map<usize, Identity>,
    assignments: List<Assignment>,
    slots: Map<Reg, PointerValue<'ctx>>,
}

impl<'ctx> TypeTests<'ctx> {
    pub(in crate::llvm::vbc_lowering) fn prepare(
        flow: &InstructionFlow,
        module: &VbcModule,
        body: &[Instruction],
        ctx: &FunctionContext<'_, 'ctx>,
    ) -> Result<Self> {
        let mut plan = Self::default();
        let tested: Set<_> = body
            .iter()
            .enumerate()
            .filter_map(|(pc, op)| {
                if let Instruction::IsType { value, .. } = op
                    && flow.reachable[pc]
                {
                    Some(*value)
                } else {
                    None
                }
            })
            .collect();
        if tested.is_empty() {
            return Ok(plan);
        }

        plan.assignments = body
            .iter()
            .map(|op| Assignment::for_instruction(module, op))
            .collect();
        let mut moves: Map<Reg, List<Reg>> = Map::new();
        for (pc, op) in plan.assignments.iter().enumerate() {
            if let Assignment::Move(dst, src) = *op
                && flow.reachable[pc]
            {
                moves.entry(dst).or_default().push(src);
            }
        }
        let reaching_registers = Self::include_move_sources(tested, &moves);
        for assignment in &mut plan.assignments {
            if let Assignment::Tag(dst, _) | Assignment::Move(dst, _) | Assignment::Forget(dst) =
                *assignment
                && !reaching_registers.contains(&dst)
            {
                *assignment = Assignment::Preserve;
            }
        }
        flow.propagate(
            body,
            Map::new(),
            &Map::new(),
            |block, values| {
                for pc in block {
                    if let Instruction::IsType { value, .. } = &body[pc] {
                        if let Some(tag) = values.get(value).copied() {
                            plan.inputs.insert(pc, tag);
                        } else {
                            plan.inputs.remove(&pc);
                        }
                    }
                    plan.assignments[pc].apply(values);
                }
            },
            |prior, incoming| {
                let count = prior.len();
                let mut changed = false;
                prior.retain(|reg, tag| {
                    let Some(other) = incoming.get(reg) else {
                        return false;
                    };
                    if tag != other && *tag != Identity::Varies {
                        *tag = Identity::Varies;
                        changed = true;
                    }
                    true
                });
                changed || count != prior.len()
            },
        )?;
        let needed: Set<Reg> = plan
            .inputs
            .iter()
            .filter_map(|(&pc, kind)| {
                if let (Identity::Varies, Instruction::IsType { value, .. }) = (kind, &body[pc]) {
                    Some(*value)
                } else {
                    None
                }
            })
            .collect();
        if needed.is_empty() {
            return Ok(plan);
        }

        let mut ordered: List<_> = Self::include_move_sources(needed, &moves)
            .into_iter()
            .collect();
        ordered.sort_unstable_by_key(|r| r.0);
        for reg in ordered {
            let slot = ctx
                .builder()
                .build_alloca(ctx.types().i64_type(), &format!("r{}_type", reg.0))
                .or_llvm_err()?;
            ctx.builder()
                .build_store(slot, ctx.types().i64_type().const_int(NO_TYPE, false))
                .or_llvm_err()?;
            plan.slots.insert(reg, slot);
        }
        Ok(plan)
    }

    /// Trace only registers that can deliver an identity to a reachable test.
    /// Unrelated locals take no space in either the CFG states or the native frame.
    fn include_move_sources(mut needed: Set<Reg>, moves: &Map<Reg, List<Reg>>) -> Set<Reg> {
        let mut pending: List<_> = needed.iter().copied().collect();
        while let Some(dst) = pending.pop() {
            for &src in moves.get(&dst).into_iter().flatten() {
                if needed.insert(src) {
                    pending.push(src);
                }
            }
        }
        needed
    }

    pub(in crate::llvm::vbc_lowering) fn record(
        &self,
        pc: usize,
        ctx: &FunctionContext<'_, 'ctx>,
    ) -> Result<()> {
        if self.slots.is_empty() {
            return Ok(());
        }
        let word = ctx.types().i64_type();
        let (slot, tag) = match self.assignments[pc] {
            Assignment::Tag(dst, id) => {
                let Some(slot) = self.slots.get(&dst) else {
                    return Ok(());
                };
                (*slot, word.const_int(id, false))
            }
            Assignment::Move(dst, src) => {
                let Some(slot) = self.slots.get(&dst) else {
                    return Ok(());
                };
                let tag = ctx
                    .builder()
                    .build_load(word, self.slots[&src], "moved_type")
                    .or_llvm_err()?;
                (*slot, tag.into_int_value())
            }
            _ => return Ok(()),
        };
        ctx.builder().build_store(slot, tag).or_llvm_err()?;
        Ok(())
    }

    pub(in crate::llvm::vbc_lowering) fn lower(
        &self,
        pc: usize,
        ctx: &mut FunctionContext<'_, 'ctx>,
        dst: Reg,
        value: Reg,
        expected: u32,
    ) -> Result<()> {
        let word = ctx.types().i64_type();
        let result = match self.inputs.get(&pc) {
            Some(Identity::Exact(id)) => {
                word.const_int(u64::from(*id == u64::from(expected)), false)
            }
            Some(Identity::Varies) => {
                let tag = ctx
                    .builder()
                    .build_load(word, self.slots[&value], "tested_type")
                    .or_llvm_err()?;
                let yes = ctx
                    .builder()
                    .build_int_compare(
                        verum_llvm::IntPredicate::EQ,
                        tag.into_int_value(),
                        word.const_int(u64::from(expected), false),
                        "type_matches",
                    )
                    .or_llvm_err()?;
                ctx.builder()
                    .build_int_z_extend(yes, word, "type_test_result")
                    .or_llvm_err()?
            }
            None => {
                return Err(LlvmLoweringError::unsupported(format!(
                    "native type test requires runtime identity for r{} at instruction {pc}",
                    value.0
                )));
            }
        };
        ctx.set_register(dst.0, result.into());
        ctx.mark_bool_register(dst.0);
        Ok(())
    }
}
