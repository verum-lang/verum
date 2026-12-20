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

// A field of a declared sum parameter has a stable nominal identity only
// when all constructors supplying that field agree. A generic record keeps
// its nominal head even when one of its own type arguments is still open.
// Erased values, transparent representations and ABI-only fields supply
// no identity. The IsType operand itself never enters this decision.
fn payload_record(
    module: &VbcModule,
    function: &verum_vbc::module::FunctionDescriptor,
    input: Reg,
    field: u32,
) -> Option<TypeId> {
    use verum_vbc::mono::TypeSubstitution;
    use verum_vbc::source_declaration_integrity::transparent_value_type;
    use verum_vbc::types::{TypeKind, TypeRef, VariantKind};

    fn owner(ty: &TypeRef) -> Option<(TypeId, &[TypeRef])> {
        match ty {
            TypeRef::Concrete(id) => Some((*id, &[])),
            TypeRef::Instantiated { base, args } => Some((*base, args)),
            _ => None,
        }
    }

    let slot = input.0 as usize;
    let params = function.semantic_params.as_ref()?;
    let declared = params.get(slot)?.as_ref()?;
    if function.closure_capture_count.is_some()
        || params.len() != function.params.len()
        || &function.params.get(slot)?.type_ref != declared
    {
        return None;
    }
    let (id, args) = owner(declared)?;
    let sum = module.get_type(id)?;
    if sum.kind != TypeKind::Sum || sum.type_params.len() != args.len() {
        return None;
    }
    let substitution = TypeSubstitution::new(&sum.type_params, args);
    let mut nominal = None;
    for variant in &sum.variants {
        let width = match variant.kind {
            VariantKind::Unit => 0,
            VariantKind::Tuple => usize::from(variant.arity),
            VariantKind::Record => variant.fields.len(),
        };
        if variant.fields.len() != width {
            return None;
        }
        let Some(member) = variant.fields.get(field as usize) else {
            continue;
        };
        let source = member.declaration_type.as_ref()?;
        if source != &member.type_ref {
            return None;
        }
        let value = substitution.apply(source).ok()?;
        let (target, arguments) = owner(&value)?;
        let record = module.get_type(target)?;
        if record.kind != TypeKind::Record
            || arguments.len() != record.type_params.len()
            || transparent_value_type(record, &module.strings)
                .ok()?
                .is_some()
            || nominal.is_some_and(|prior| prior != target)
        {
            return None;
        }
        nominal = Some(target);
    }
    nominal
}

// A declared record parameter has a stable nominal identity on entry when the
// signature preserves its exact verified declaration type and the record is
// not a transparent wrapper. Generic records keep their nominal head even when
// one of their own type arguments is still open.
fn parameter_records(
    module: &VbcModule,
    function: &verum_vbc::module::FunctionDescriptor,
    reaching: &Set<Reg>,
) -> Map<Reg, Identity> {
    use verum_vbc::source_declaration_integrity::transparent_value_type;
    use verum_vbc::types::{TypeKind, TypeRef};

    let mut initial = Map::new();
    let Some(params) = function.semantic_params.as_ref() else {
        return initial;
    };
    if function.closure_capture_count.is_some() || params.len() != function.params.len() {
        return initial;
    }
    for (slot, declared) in params.iter().enumerate() {
        let Ok(reg_idx) = u16::try_from(slot) else {
            break;
        };
        let reg = Reg(reg_idx);
        if !reaching.contains(&reg) {
            continue;
        }
        let Some(declared) = declared.as_ref() else {
            continue;
        };
        if &function.params[slot].type_ref != declared {
            continue;
        }
        let (target, arguments): (TypeId, &[TypeRef]) = match declared {
            TypeRef::Concrete(id) => (*id, &[]),
            TypeRef::Instantiated { base, args } => (*base, args),
            _ => continue,
        };
        let Some(record) = module.get_type(target) else {
            continue;
        };
        if record.kind != TypeKind::Record
            || arguments.len() != record.type_params.len()
            || transparent_value_type(record, &module.strings)
                .ok()
                .flatten()
                .is_some()
        {
            continue;
        }
        initial.insert(reg, Identity::Exact(u64::from(target.0)));
    }
    initial
}

// Register numbers are reused. Intersect the live input positions at each
// join, and discard them on mutation, opaque operations and recovery edges.
// Do this before pruning assignments for unrelated tested registers.
fn classify_payloads(
    flow: &InstructionFlow,
    module: &VbcModule,
    function: &verum_vbc::module::FunctionDescriptor,
    body: &[Instruction],
    assignments: &mut [Assignment],
) -> Result<()> {
    let mut candidates = Map::new();
    let mut inputs = Set::new();
    for (pc, op) in body.iter().enumerate() {
        if let Instruction::GetVariantData {
            dst,
            variant,
            field,
        } = *op
            && flow.reachable[pc]
            && let Some(id) = payload_record(module, function, variant, field)
        {
            inputs.insert(variant);
            candidates.insert(pc, (variant, Assignment::Tag(dst, u64::from(id.0))));
        }
    }
    if inputs.is_empty() {
        return Ok(());
    }
    flow.propagate(
        body,
        inputs,
        &Set::new(),
        |block, available| {
            for pc in block {
                if let Some((source, _)) = candidates.get(&pc)
                    && !available.contains(source)
                {
                    candidates.remove(&pc);
                }
                if matches!(
                    body[pc],
                    Instruction::SetVariantData { .. } | Instruction::SetF { .. }
                ) {
                    available.clear();
                    continue;
                }
                match assignments[pc] {
                    Assignment::Tag(dst, _)
                    | Assignment::Move(dst, _)
                    | Assignment::Forget(dst) => {
                        available.remove(&dst);
                    }
                    Assignment::Invalidate => available.clear(),
                    Assignment::Preserve => {}
                }
            }
        },
        |prior, incoming| {
            let count = prior.len();
            prior.retain(|reg| incoming.contains(reg));
            count != prior.len()
        },
    )?;
    for (pc, (_, assignment)) in candidates {
        assignments[pc] = assignment;
    }
    Ok(())
}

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
        function: &verum_vbc::module::FunctionDescriptor,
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
        classify_payloads(flow, module, function, body, &mut plan.assignments)?;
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
        let initial = parameter_records(module, function, &reaching_registers);
        flow.propagate(
            body,
            initial.clone(),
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
            let seed = match initial.get(&reg) {
                Some(Identity::Exact(id)) => *id,
                _ => NO_TYPE,
            };
            ctx.builder()
                .build_store(slot, ctx.types().i64_type().const_int(seed, false))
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
                let target = ctx.vbc_module()
                    .map(|module| module.display_type_id(TypeId(expected)))
                    .unwrap_or_else(|| format!("type #{expected}"));
                return Err(LlvmLoweringError::unsupported(format!(
                    "{} at VBC instruction {pc} (IsType): native type test requires runtime identity for r{} against `{target}`",
                    ctx.function_name(), value.0,
                )));
            }
        };
        ctx.set_register(dst.0, result.into());
        ctx.mark_bool_register(dst.0);
        Ok(())
    }
}
