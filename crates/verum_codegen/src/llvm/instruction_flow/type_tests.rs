//! Runtime type identity for values whose native representation erases their VBC tag.
//! A join of different known producers carries the selected tag through the same
//! control flow as the value. An unclassified producer never authorizes a type test.
use super::InstructionFlow;
use crate::llvm::{
    context::FunctionContext,
    error::{BuildExt, CallSiteExt, LlvmLoweringError, Result},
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

/// Checks whether a `dyn Protocol` object type has at least one concrete
/// implementor in the closed native module, no unconstrained blanket impl on
/// any bound protocol, and every concrete implementor is a non-transparent
/// heap-allocated record or sum whose `ObjectHeader` at offset 0 carries its
/// nominal `TypeId`.
fn dynamic_protocol_has_heap_header_identity(
    module: &VbcModule,
    object: &verum_vbc::types::DynamicProtocolType,
) -> bool {
    use verum_vbc::source_declaration_integrity::transparent_value_type;
    use verum_vbc::types::TypeKind;

    if object.bounds.is_empty() {
        return false;
    }
    let required: List<_> = object.bounds.iter().map(|b| b.protocol).collect();
    // Reject if any bound protocol has an unconstrained blanket impl that could
    // cover primitives or non-heap wrappers.
    for ty in &module.types {
        if ty
            .blanket_implementations
            .iter()
            .any(|row| required.contains(&row.protocol))
        {
            return false;
        }
    }
    let mut implementor_count = 0usize;
    for ty in &module.types {
        let implements_all = required
            .iter()
            .all(|proto| ty.protocols.iter().any(|row| row.protocol == *proto));
        if !implements_all {
            continue;
        }
        if ty.id.is_builtin()
            || !matches!(ty.kind, TypeKind::Record | TypeKind::Sum)
            || transparent_value_type(ty, &module.strings)
                .ok()
                .flatten()
                .is_some()
        {
            return false;
        }
        implementor_count += 1;
    }
    implementor_count > 0
}

/// Extracts the dynamic protocol object from `&dyn Proto` / `dyn Proto`.
fn peel_dynamic_protocol(ty: &verum_vbc::types::TypeRef) -> Option<&verum_vbc::types::DynamicProtocolType> {
    use verum_vbc::types::TypeRef;
    match ty {
        TypeRef::Dynamic(object) => Some(object),
        TypeRef::Reference { inner, .. } => match inner.as_ref() {
            TypeRef::Dynamic(object) => Some(object),
            _ => None,
        },
        _ => None,
    }
}

/// Returns true if parameter `input` is a verified record (or reference to one)
/// whose field `field_idx` has declared type `&dyn Proto` / `dyn Proto` where
/// every implementor in the closed module carries a heap `ObjectHeader.type_id`.
fn dynamic_field_has_heap_header(
    module: &VbcModule,
    function: &verum_vbc::module::FunctionDescriptor,
    input: Reg,
    field_idx: u32,
) -> bool {
    use verum_vbc::source_declaration_integrity::transparent_value_type;
    use verum_vbc::types::{TypeKind, TypeRef};

    let slot = input.0 as usize;
    let Some(params) = function.semantic_params.as_ref() else {
        return false;
    };
    if function.closure_capture_count.is_some() || params.len() != function.params.len() {
        return false;
    }
    let Some(declared) = params.get(slot).and_then(Option::as_ref) else {
        return false;
    };
    let owner_ty = match declared {
        TypeRef::Reference { inner, .. } => inner.as_ref(),
        other => other,
    };
    let (id, args): (TypeId, &[TypeRef]) = match owner_ty {
        TypeRef::Concrete(id) => (*id, &[]),
        TypeRef::Instantiated { base, args } => (*base, args),
        _ => return false,
    };
    let Some(record) = module.get_type(id) else {
        return false;
    };
    if record.kind != TypeKind::Record
        || record.type_params.len() != args.len()
        || transparent_value_type(record, &module.strings)
            .ok()
            .flatten()
            .is_some()
    {
        return false;
    }
    let Some(field) = record.fields.get(field_idx as usize) else {
        return false;
    };
    let field_ty = field.declaration_type.as_ref().unwrap_or(&field.type_ref);
    peel_dynamic_protocol(field_ty)
        .is_some_and(|object| dynamic_protocol_has_heap_header_identity(module, object))
}

/// Checks whether a parameter register `input` is never overwritten and never
/// has its local cell address mutated anywhere in `body`.
fn parameter_register_is_unmodified(body: &[Instruction], input: Reg) -> bool {
    for op in body {
        match op {
            Instruction::LocalStorage { local, .. } if *local == input => return false,
            Instruction::RefMut { src, .. }
            | Instruction::RefChecked { src, .. }
            | Instruction::RefUnsafe { src, .. }
                if *src == input =>
            {
                return false;
            }
            _ => {}
        }
        if let Some(ops) = crate::llvm::array_storage::operands::Operands::for_packed_result(op) {
            use crate::llvm::array_storage::operands::Assignment as OpAssign;
            let writes = match ops.assignment {
                OpAssign::None => false,
                OpAssign::Overwrite(r) | OpAssign::Allocate(r) | OpAssign::Move(r, _) => {
                    r == input
                }
                OpAssign::OverwritePair(a, b) => a == input || b == input,
                OpAssign::OverwriteRange(range) => range.iter().any(|r| r == input),
            };
            if writes {
                return false;
            }
        } else {
            // Check instructions outside Operands::for_packed_result that write a single dst.
            match op {
                Instruction::TypeIdentity { dst, .. }
                | Instruction::TypeInspect { dst, .. }
                | Instruction::TypeLayout { dst, .. }
                | Instruction::IsType { dst, .. }
                | Instruction::Clone { dst, .. }
                | Instruction::RetainCopy { dst, .. }
                | Instruction::LoadF { dst, .. }
                | Instruction::LoadT { dst, .. } => {
                    if *dst == input {
                        return false;
                    }
                }
                Instruction::Jmp { .. }
                | Instruction::JmpIf { .. }
                | Instruction::JmpNot { .. }
                | Instruction::JmpCmp { .. }
                | Instruction::Switch { .. }
                | Instruction::Ret { .. }
                | Instruction::RetV
                | Instruction::Nop
                | Instruction::TryBegin { .. }
                | Instruction::TryEnd
                | Instruction::SetCallWitness { .. }
                | Instruction::BindMethodReceiver { .. }
                | Instruction::BindProtocolReceiver { .. }
                | Instruction::Panic { .. }
                | Instruction::Throw { .. } => {}
                _ => return false,
            }
        }
    }
    true
}

/// Identifies `GetF` loads of verified `&dyn Proto` fields on unmodified record
/// parameters where every implementor in the closed module carries a heap
/// `ObjectHeader.type_id`.
fn classify_dynamic_fields(
    flow: &InstructionFlow,
    module: &VbcModule,
    function: &verum_vbc::module::FunctionDescriptor,
    body: &[Instruction],
    assignments: &mut [Assignment],
) {
    for (pc, op) in body.iter().enumerate() {
        if let Instruction::GetF {
            dst,
            obj,
            field_idx,
        } = *op
            && flow.reachable[pc]
            && dynamic_field_has_heap_header(module, function, obj, field_idx)
            && parameter_register_is_unmodified(body, obj)
        {
            assignments[pc] = Assignment::HeapHeader(dst);
        }
    }
}

/// Seeds verified `&dyn Proto` parameters when every implementor of the bound
/// protocol(s) in the closed module carries a heap `ObjectHeader.type_id`.
fn parameter_dynamic_objects(
    module: &VbcModule,
    function: &verum_vbc::module::FunctionDescriptor,
    reaching: &Set<Reg>,
    initial: &mut Map<Reg, Identity>,
) {
    let Some(params) = function.semantic_params.as_ref() else {
        return;
    };
    if function.closure_capture_count.is_some() || params.len() != function.params.len() {
        return;
    }
    for (slot, declared) in params.iter().enumerate() {
        let Ok(reg_idx) = u16::try_from(slot) else {
            break;
        };
        let reg = Reg(reg_idx);
        if !reaching.contains(&reg) || initial.contains_key(&reg) {
            continue;
        }
        let Some(declared) = declared.as_ref() else {
            continue;
        };
        if peel_dynamic_protocol(declared)
            .is_some_and(|object| dynamic_protocol_has_heap_header_identity(module, object))
        {
            initial.insert(reg, Identity::HeapHeader);
        }
    }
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
                    | Assignment::HeapHeader(dst)
                    | Assignment::ExceptionTag(dst)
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
    HeapHeader,
    ExceptionTag,
    Varies,
}

#[derive(Clone, Copy)]
enum Assignment {
    Tag(Reg, u64),
    HeapHeader(Reg),
    ExceptionTag(Reg),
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
            I::GetException { dst } => Self::ExceptionTag(*dst),
            I::GetF { dst, .. } | I::GetVariantData { dst, .. } => Self::Forget(*dst),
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
            | I::Panic { .. }
            | I::Throw { .. }
            | I::Unreachable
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
            Self::HeapHeader(dst) => {
                values.insert(dst, Identity::HeapHeader);
            }
            Self::ExceptionTag(dst) => {
                values.insert(dst, Identity::ExceptionTag);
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
        let observed: Set<_> = body
            .iter()
            .enumerate()
            .filter_map(|(pc, op)| {
                if !flow.reachable[pc] {
                    return None;
                }
                match op {
                    Instruction::IsType { value, .. } => Some(*value),
                    Instruction::Throw { error } => Some(*error),
                    _ => None,
                }
            })
            .collect();
        if observed.is_empty() {
            return Ok(plan);
        }

        plan.assignments = body
            .iter()
            .map(|op| Assignment::for_instruction(module, op))
            .collect();
        classify_payloads(flow, module, function, body, &mut plan.assignments)?;
        classify_dynamic_fields(flow, module, function, body, &mut plan.assignments);
        let mut moves: Map<Reg, List<Reg>> = Map::new();
        for (pc, op) in plan.assignments.iter().enumerate() {
            if let Assignment::Move(dst, src) = *op
                && flow.reachable[pc]
            {
                moves.entry(dst).or_default().push(src);
            }
        }
        let reaching_registers = Self::include_move_sources(observed, &moves);
        for assignment in &mut plan.assignments {
            if let Assignment::Tag(dst, _)
            | Assignment::HeapHeader(dst)
            | Assignment::ExceptionTag(dst)
            | Assignment::Move(dst, _)
            | Assignment::Forget(dst) = *assignment
                && !reaching_registers.contains(&dst)
            {
                *assignment = Assignment::Preserve;
            }
        }
        let mut initial = parameter_records(module, function, &reaching_registers);
        parameter_dynamic_objects(module, function, &reaching_registers, &mut initial);
        flow.propagate(
            body,
            initial.clone(),
            &Map::new(),
            |block, values| {
                for pc in block {
                    match &body[pc] {
                        Instruction::IsType { value, .. } => {
                            if let Some(tag) = values.get(value).copied() {
                                plan.inputs.insert(pc, tag);
                            } else {
                                plan.inputs.remove(&pc);
                            }
                        }
                        Instruction::Throw { error } => {
                            if let Some(tag) = values.get(error).copied() {
                                plan.inputs.insert(pc, tag);
                            } else {
                                plan.inputs.remove(&pc);
                            }
                        }
                        _ => {}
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
            .filter_map(|(&pc, kind)| match (kind, &body[pc]) {
                (Identity::Varies | Identity::ExceptionTag, Instruction::IsType { value, .. }) => {
                    Some(*value)
                }
                (Identity::Varies | Identity::ExceptionTag, Instruction::Throw { error }) => {
                    Some(*error)
                }
                _ => None,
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
                Some(Identity::Exact(id)) => ctx.types().i64_type().const_int(*id, false),
                Some(Identity::HeapHeader) => {
                    Self::emit_heap_header_type_id(ctx, reg)?
                }
                _ => ctx.types().i64_type().const_int(NO_TYPE, false),
            };
            ctx.builder().build_store(slot, seed).or_llvm_err()?;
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

    /// Emits a null-guarded load of `ObjectHeader.type_id` (offset 0, `u32`,
    /// zero-extended to `i64`) from a verified heap-object register (`Pointer`,
    /// `Int` address, or CBGR `ThinRef` struct with pointer at field 0).
    /// Returns `NO_TYPE` when the pointer is null.
    fn emit_heap_header_type_id(
        ctx: &FunctionContext<'_, 'ctx>,
        reg: Reg,
    ) -> Result<verum_llvm::values::IntValue<'ctx>> {
        use verum_llvm::values::BasicValueEnum;
        let word = ctx.types().i64_type();
        let val = ctx.get_register(reg.0)?;
        let ptr_ty = ctx.types().ptr_type();
        let ptr = match val {
            BasicValueEnum::PointerValue(p) => p,
            BasicValueEnum::IntValue(i) => ctx
                .builder()
                .build_int_to_ptr(i, ptr_ty, "is_type_obj_ptr")
                .or_llvm_err()?,
            BasicValueEnum::StructValue(sv) if sv.get_type().count_fields() > 0 => {
                let first = ctx
                    .builder()
                    .build_extract_value(sv, 0, "is_type_ref_ptr")
                    .or_llvm_err()?;
                match first {
                    BasicValueEnum::PointerValue(p) => p,
                    BasicValueEnum::IntValue(i) => ctx
                        .builder()
                        .build_int_to_ptr(i, ptr_ty, "is_type_ref_inttoptr")
                        .or_llvm_err()?,
                    _ => return Ok(word.const_int(NO_TYPE, false)),
                }
            }
            _ => return Ok(word.const_int(NO_TYPE, false)),
        };
        let is_null = ctx
            .builder()
            .build_is_null(ptr, "is_type_obj_null")
            .or_llvm_err()?;
        let current_fn = ctx.function();
        let load_bb = ctx.llvm_context().append_basic_block(current_fn, "is_type_hdr_load");
        let null_bb = ctx.llvm_context().append_basic_block(current_fn, "is_type_hdr_null");
        let merge_bb = ctx.llvm_context().append_basic_block(current_fn, "is_type_hdr_merge");
        ctx.builder()
            .build_conditional_branch(is_null, null_bb, load_bb)
            .or_llvm_err()?;

        ctx.builder().position_at_end(load_bb);
        let raw_id = ctx
            .builder()
            .build_load(ctx.types().i32_type(), ptr, "obj_hdr_type_id")
            .or_llvm_err()?
            .into_int_value();
        let id_i64 = ctx
            .builder()
            .build_int_z_extend(raw_id, word, "obj_hdr_type_id_i64")
            .or_llvm_err()?;
        ctx.builder().build_unconditional_branch(merge_bb).or_llvm_err()?;

        ctx.builder().position_at_end(null_bb);
        let missing = word.const_int(NO_TYPE, false);
        ctx.builder().build_unconditional_branch(merge_bb).or_llvm_err()?;

        ctx.builder().position_at_end(merge_bb);
        let phi = ctx
            .builder()
            .build_phi(word, "is_type_hdr_id")
            .or_llvm_err()?;
        phi.add_incoming(&[(&id_i64, load_bb), (&missing, null_bb)]);
        Ok(phi.as_basic_value().into_int_value())
    }

    fn emit_exception_type_id(
        ctx: &FunctionContext<'_, 'ctx>,
    ) -> Result<verum_llvm::values::IntValue<'ctx>> {
        let word = ctx.types().i64_type();
        let last_type = crate::llvm::error::get_or_declare_function(
            ctx.get_module(),
            "verum_exception_last_type",
            word.fn_type(&[], false),
        );
        let tag = ctx
            .builder()
            .build_call(last_type, &[], "exception_type_id")
            .or_llvm_err()?
            .basic_value_or("verum_exception_last_type returned void")?
            .into_int_value();
        Ok(tag)
    }

    fn emit_set_exception_type_from_tag(
        ctx: &FunctionContext<'_, 'ctx>,
        tag: verum_llvm::values::IntValue<'ctx>,
    ) -> Result<()> {
        let word = ctx.types().i64_type();
        let is_none = ctx
            .builder()
            .build_int_compare(
                verum_llvm::IntPredicate::EQ,
                tag,
                word.const_int(NO_TYPE, false),
                "throw_type_none",
            )
            .or_llvm_err()?;
        let plus_one = ctx
            .builder()
            .build_int_add(tag, word.const_int(1, false), "throw_type_encoded")
            .or_llvm_err()?;
        let encoded = ctx
            .builder()
            .build_select(is_none, word.const_zero(), plus_one, "throw_type_slot")
            .or_llvm_err()?;
        let set_type = crate::llvm::error::get_or_declare_function(
            ctx.get_module(),
            "verum_exception_set_type",
            ctx.types().void_type().fn_type(&[word.into()], false),
        );
        ctx.builder()
            .build_call(set_type, &[encoded.into()], "")
            .or_llvm_err()?;
        Ok(())
    }

    pub(in crate::llvm::vbc_lowering) fn emit_throw_type(
        &self,
        pc: usize,
        ctx: &FunctionContext<'_, 'ctx>,
        error: Reg,
    ) -> Result<()> {
        let word = ctx.types().i64_type();
        match self.inputs.get(&pc) {
            Some(Identity::Exact(id)) => {
                let encoded = if *id == NO_TYPE { 0 } else { id.wrapping_add(1) };
                let set_type = crate::llvm::error::get_or_declare_function(
                    ctx.get_module(),
                    "verum_exception_set_type",
                    ctx.types().void_type().fn_type(&[word.into()], false),
                );
                ctx.builder()
                    .build_call(set_type, &[word.const_int(encoded, false).into()], "")
                    .or_llvm_err()?;
            }
            Some(Identity::HeapHeader) => {
                let tag = Self::emit_heap_header_type_id(ctx, error)?;
                Self::emit_set_exception_type_from_tag(ctx, tag)?;
            }
            Some(Identity::Varies | Identity::ExceptionTag) => {
                let tag = ctx
                    .builder()
                    .build_load(word, self.slots[&error], "throw_type")
                    .or_llvm_err()?
                    .into_int_value();
                Self::emit_set_exception_type_from_tag(ctx, tag)?;
            }
            None => {
                let set_type = crate::llvm::error::get_or_declare_function(
                    ctx.get_module(),
                    "verum_exception_set_type",
                    ctx.types().void_type().fn_type(&[word.into()], false),
                );
                ctx.builder()
                    .build_call(set_type, &[word.const_zero().into()], "")
                    .or_llvm_err()?;
            }
        }
        Ok(())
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
            Assignment::HeapHeader(dst) => {
                let Some(slot) = self.slots.get(&dst) else {
                    return Ok(());
                };
                let tag = Self::emit_heap_header_type_id(ctx, dst)?;
                (*slot, tag)
            }
            Assignment::ExceptionTag(dst) => {
                let Some(slot) = self.slots.get(&dst) else {
                    return Ok(());
                };
                let tag = Self::emit_exception_type_id(ctx)?;
                (*slot, tag)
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
            Some(Identity::HeapHeader) => {
                let tag = Self::emit_heap_header_type_id(ctx, value)?;
                let yes = ctx
                    .builder()
                    .build_int_compare(
                        verum_llvm::IntPredicate::EQ,
                        tag,
                        word.const_int(u64::from(expected), false),
                        "type_matches",
                    )
                    .or_llvm_err()?;
                ctx.builder()
                    .build_int_z_extend(yes, word, "type_test_result")
                    .or_llvm_err()?
            }
            Some(Identity::Varies | Identity::ExceptionTag) => {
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
