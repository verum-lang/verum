//! Bind a completed scalar repetition to a shared, read-only parameter.
//! The local flow proves a shape up to Ref. Actual selection, closed callers,
//! private storage and the surviving call operand remain native obligations.
use super::{Repeat, repetitions};
use crate::llvm::{
    Result,
    array_storage::{
        ArrayStorage, ByteReaderKind, ByteView, ContainerInputs, ReadStorage, ViewStorage,
        operands::Operands,
    },
    vbc_lowering::instruction_flow::{InstructionFlow, unwind_cleanup_ranges},
};
use verum_common::{Map, Maybe, Set};
use verum_vbc::{
    Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    array_storage::ArrayResultFact,
    module::{CallingConvention, ConstId, Constant, FunctionDescriptor},
    types::{CbgrTier, Mutability},
};

const MAX_BODY: usize = 4096;

// Restrict the proof to operations with complete operand roles. In particular,
// Ret, control predicates and the bases of indexed operations are not escapes
// in the projection analysis. Handle them here before reusing its decoder.
fn disjoint(op: &I, protected: &Set<Reg>) -> bool {
    match op {
        I::Jmp { .. } | I::Nop | I::RetV | I::TryEnd | I::RethrowException => true,
        I::JmpIf { cond, .. } | I::JmpNot { cond, .. } | I::Ret { value: cond } => {
            !protected.contains(cond)
        }
        I::JmpCmp { a, b, .. } => !protected.contains(a) && !protected.contains(b),
        I::CvtFI { dst, src, .. } => !protected.contains(dst) && !protected.contains(src),
        I::SetE { arr, .. } | I::GetE { arr, .. } if protected.contains(arr) => false,
        I::LoadI { .. }
        | I::LoadSmallI { .. }
        | I::LoadK { .. }
        | I::LoadUnit { .. }
        | I::LoadFalse { .. }
        | I::LoadTrue { .. }
        | I::Mov { .. }
        | I::BinaryI { .. }
        | I::BinaryF { .. }
        | I::CmpF { .. }
        | I::CmpI { .. }
        | I::UnaryI { .. }
        | I::UnaryF { .. }
        | I::New { .. }
        | I::SetF { .. }
        | I::GetF { .. }
        | I::IsVar { .. }
        | I::GetVariantData { .. }
        | I::CloneTyped { .. }
        | I::DropTyped { .. }
        | I::GetE { .. }
        | I::SetE { .. }
        | I::ListPush { .. }
        | I::NewList { .. }
        | I::Call { .. }
        | I::CallM { .. }
        | I::BindMethodReceiver { .. }
        | I::Ref { .. } => {
            Operands::decode(op).is_some_and(|roles| roles.preserves_slice_parameters(protected))
        }
        _ => false,
    }
}

fn reader(f: &FunctionDescriptor) -> Maybe<(TypeId, u64)> {
    let [param] = f.params.as_slice() else {
        return None;
    };
    let TypeRef::Array { element, length } = &param.type_ref else {
        return None;
    };
    let TypeRef::Concrete(element @ (TypeId::FLOAT | TypeId::INT)) = **element else {
        return None;
    };
    // The argument ordinal is meaningful only in the plain native ABI.
    // Static associated functions are allowed; implicit self is not.
    if !f.has_source_body
        || !f.has_definition()
        || f.register_count == 0
        || f.is_generic
        || !f.type_params.is_empty()
        || f.invocation_type_params != 0
        || f.closure_capture_count.is_some()
        || !f.contexts.is_empty()
        || f.is_generator
        || f.is_gpu_only
        || f.suspend_point_count != 0
        || f.intrinsic_name.is_some()
        || f.calling_convention != CallingConvention::C
        || f.source_signature
            .as_ref()
            .is_some_and(|s| s.is_async || s.is_variadic || s.is_method())
        || param.is_mut
        || *length == 0
        || !matches!(f.semantic_parameter_types()?,
        [Some(TypeRef::Reference { inner, mutability: Mutability::Immutable, tier: CbgrTier::Tier0 })]
            if inner.as_ref() == &param.type_ref)
    {
        return None;
    }
    let body = f.instructions.as_deref()?;
    if body.len() > MAX_BODY {
        return None;
    }
    let input = Reg(0);
    let protected = Set::from_iter([input]);
    let mut found = false;
    for op in body {
        match op {
            I::GetE { arr, dst, idx } if *arr == input && *dst != input && *idx != input => {
                found = true
            }
            // No recovery instruction is exempted from the all-body check.
            I::TryBegin { .. } => (),
            op if disjoint(op, &protected) => (),
            _ => return None,
        }
    }
    found.then_some((element, *length))
}

fn scalar_store(module: &VbcModule, prefix: &[I], value: Reg, element: TypeId) -> bool {
    // Assignment evaluates the RHS before it materializes a literal index.
    // Search only this basic block. Skip exclusively independent immediate
    // integer writes; a clobber, unknown operation or block entry stops here.
    let Some(producer) = prefix.iter().rev().find(
        |op| !matches!(op, I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } if *dst != value),
    ) else {
        return false;
    };
    match producer {
        I::LoadK { dst, const_id } if *dst == value => matches!(
            (module.get_constant(ConstId(*const_id)), element),
            (Some(Constant::Float(_)), TypeId::FLOAT) | (Some(Constant::Int(_)), TypeId::INT)
        ),
        // Successful explicit Float operations always publish a Float result.
        // BinaryI can instead select floating or wide arithmetic, and UnaryI
        // can promote as well. Their opcodes alone never certify an Int word.
        I::BinaryF { dst, .. } | I::UnaryF { dst, .. } => *dst == value && element == TypeId::FLOAT,
        I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } => *dst == value && element == TypeId::INT,
        _ => false,
    }
}

// Nothing may intervene between Ref, its consecutive register moves, and
// the sole direct argument. A second edge into that suffix is not a loan.
fn consumer(
    flow: &InstructionFlow,
    body: &[I],
    pc: usize,
    mut value: Reg,
    owners: &Set<Reg>,
) -> Maybe<(usize, u32)> {
    if owners.contains(&value) {
        return None;
    }
    for site in pc + 1..body.len().min(pc + 65) {
        if flow.starts.binary_search(&site).is_ok() {
            return None;
        }
        match &body[site] {
            I::Mov { dst, src } if *src == value && !owners.contains(dst) => value = *dst,
            I::Call { func_id, args, .. } if args.count == 1 && args.start == value => {
                return Some((site, *func_id));
            }
            _ => return None,
        }
    }
    None
}

// Kill the fact on any publication, alias, overwrite or recovery. Re-entry
// can establish a new fact only at the independently proved fresh handoff.
fn uses(
    module: &VbcModule,
    flow: &InstructionFlow,
    body: &[I],
    inputs: &ContainerInputs,
    bounds: &Map<usize, (Reg, u64)>,
    handoff: usize,
    repeat: &Repeat,
    owner: Reg,
    cleanups: &Map<usize, usize>,
) -> Result<Map<usize, (usize, u32)>> {
    let owners = Set::from_iter([owner, repeat.list]);
    let mut loans = Map::new();
    flow.propagate(
        body,
        false,
        &false,
        |block, live| {
            let start = block.start;
            for pc in block {
                if pc == handoff {
                    *live = true;
                    continue;
                }
                loans.remove(&pc);
                if !*live {
                    continue;
                }
                let op = &body[pc];
                *live = match op {
                    I::Ref { src, dst } if *src == owner => {
                        if let Some(call) = consumer(flow, body, pc, *dst, &owners) {
                            loans.insert(pc, call);
                        }
                        false
                    }
                    I::TryBegin { handler_offset } => pc
                        .checked_add_signed(*handler_offset as isize)
                        .is_some_and(|target| cleanups.contains_key(&target)),
                    I::SetE { arr, idx, value } if *arr == owner => {
                        !owners.contains(idx)
                            && !owners.contains(value)
                            && bounds
                                .get(&pc)
                                .is_none_or(|guard| *guard == (*idx, repeat.length as u64))
                            && inputs
                                .get(&pc)
                                .is_none_or(|fact| *fact == (owner, Some(ArrayResultFact::List)))
                            && scalar_store(module, &body[start..pc], *value, repeat.element)
                    }
                    _ => disjoint(op, &owners),
                };
            }
        },
        |before, incoming| {
            let changed = *before && !*incoming;
            *before &= *incoming;
            changed
        },
    )?;
    Ok(loans)
}

impl ArrayStorage {
    pub(in crate::llvm) fn plan_word_loans<'a>(
        &mut self,
        module: &VbcModule,
        flow: &InstructionFlow,
        f: &FunctionDescriptor,
        body: &[I],
        inputs: &ContainerInputs,
        selected: impl Fn(u32) -> Maybe<&'a FunctionDescriptor>,
    ) -> Result<()> {
        if body.len() > MAX_BODY {
            return Ok(());
        }
        let reads = reader(f);
        let loans = body.iter().any(|op| matches!(op, I::Ref { .. }))
            && body.iter().any(|op| matches!(op, I::ListPush { .. }));
        if (reads.is_none() && !loans) || f.instructions.as_deref() != Some(body) {
            return Ok(());
        }
        if let Some((element, count)) = reads {
            self.byte_reads.insert(Reg(0), count);
            self.read_storage
                .insert(Reg(0), ReadStorage::Repeated(element));
        }
        if !loans {
            return Ok(());
        }
        let mut allocations = Map::new();
        for (pc, op) in body.iter().enumerate() {
            if matches!(op, I::NewList { .. }) {
                if allocations.len() == 64 {
                    return Ok(());
                }
                let bit = 1u64 << allocations.len();
                allocations.insert(pc, bit);
            }
        }
        let cleanups = unwind_cleanup_ranges(body);
        let mut readers = Map::new();
        for (handoff, repeat) in repetitions(body, module, &allocations)? {
            let I::Mov { dst: owner, .. } = body[handoff] else {
                continue;
            };
            if !body
                .iter()
                .any(|op| matches!(op, I::Ref { src, .. } if *src == owner))
            {
                continue;
            }
            let count = repeat.length as u64;
            let element = repeat.element;
            for (pc, (call, id)) in uses(
                module,
                flow,
                body,
                inputs,
                &self.table_bounds,
                handoff,
                &repeat,
                owner,
                &cleanups,
            )? {
                let Some(callee) = selected(id) else { continue };
                if *readers.entry(callee.id).or_insert_with(|| reader(callee))
                    != Some((element, count))
                    || self.list_borrows.contains_key(&pc)
                    || self.verified_reader_calls.contains_key(&call)
                {
                    continue;
                }
                let allocation = repeat.list;
                self.copy_slots.insert((pc, allocation));
                self.copy_slots.insert((pc, owner));
                self.list_borrows.insert(
                    pc,
                    (
                        owner,
                        ByteView {
                            storage: ViewStorage::Repeated {
                                element,
                                allocation,
                            },
                            count,
                            initializer: None,
                        },
                    ),
                );
                self.verified_reader_calls.insert(
                    call,
                    (0, callee.id, count, ByteReaderKind::Repeated(element)),
                );
            }
        }
        Ok(())
    }
}
