//! Physical storage for projections of returned fixed byte arrays. Trace the
//! returned word to a private allocation or a single direct forwarding edge.
//! Source signatures only constrain candidates. They never grant a layout.
use super::{
    ArrayResultFact, ArrayReturns, ArrayStorage, ContainerInputs, LlvmLoweringError, Result,
};
use crate::llvm::{context::FunctionContext, vbc_lowering::instruction_flow::InstructionFlow};
use verum_common::{List, Map, Maybe};
use verum_llvm::values::FunctionValue;
use verum_vbc::{
    instruction::{CbgrSubOpcode, Instruction as I, MemSubOpcode, Reg},
    module::{CallingConvention, FunctionDescriptor, FunctionId, VbcModule},
    types::{TypeId, TypeRef},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) struct ProjectedReturn {
    pub target: FunctionId,
    pub fact: ArrayResultFact,
    pub edge: Maybe<(usize, Reg, FunctionId)>,
    pub receiver: Maybe<(usize, Reg)>,
}

#[derive(Default)]
pub(super) struct Plan<'ctx> {
    // A failed lookup, cycle or mismatched declaration leaves the chain unproved.
    pending: Map<FunctionValue<'ctx>, List<(FunctionValue<'ctx>, ProjectedReturn)>>,
}

impl<'ctx> Plan<'ctx> {
    pub(super) fn observe(
        &mut self,
        module: &VbcModule,
        f: &FunctionDescriptor,
        target: FunctionValue<'ctx>,
        selected: &impl Fn(u32) -> Maybe<FunctionValue<'ctx>>,
        body: &[I],
        returns: &mut ArrayReturns<'ctx>,
    ) {
        let norm_return = super::normalize_byte_array(Some(module), &f.return_type);
        let TypeRef::Array { element, length } = norm_return.as_ref() else {
            return;
        };
        if *length == 0
            || body.len() > 4096
            || !f.contexts.is_empty()
            || f.closure_capture_count.is_some()
            || f.is_generic
            || !f.type_params.is_empty()
            || f.invocation_type_params != 0
            || f.is_generator
            || f.is_gpu_only
            || f.suspend_point_count != 0
            || f.requires_intrinsic_implementation()
            || !f.has_definition()
            || f.calling_convention != CallingConvention::C
            || f.semantic_return.as_ref().is_some_and(|ty| {
                super::normalize_byte_array(Some(module), ty).as_ref() != norm_return.as_ref()
            })
            || !module
                .get_function(f.id)
                .is_some_and(|d| std::ptr::eq(d, f))
            || target.get_type().is_var_arg()
            || !target
                .get_type()
                .get_return_type()
                .is_some_and(|ty| ty.is_int_type() && ty.into_int_type().get_bit_width() == 64)
        {
            return;
        }
        if **element != TypeRef::Concrete(TypeId::U8) {
            // Concrete monomorphized `InitMemory` `SlotArray` callees (e.g.
            // `zeroed<[&unsafe Byte; 4]>`) return a heap `List` of 8-byte slots
            // and already carry `ArrayResultFact::List` in `returns.arrays`.
            // Record them in `returns.projections` so callers whose CFG splits
            // across `TryBegin` drop scopes or branches still prove slot-strided
            // `RefSlice` projections (`layout.stride == 0`).
            if returns.arrays.get(&target) == Some(&ArrayResultFact::List)
                && matches!(
                    verum_vbc::type_layout::storage_init_layout(module, &f.return_type),
                    Ok(Some(verum_vbc::type_layout::StorageInitLayout::SlotArray { .. }))
                )
            {
                returns.projections.insert(
                    target,
                    ProjectedReturn {
                        target: f.id,
                        fact: ArrayResultFact::List,
                        edge: None,
                        receiver: None,
                    },
                );
            }
            return;
        }
        let Ok(flow) = InstructionFlow::build(module, body) else {
            return;
        };
        // The ordinary return summary already covers linear List builders.
        // A non-linear builder proves only the representation of a closed
        // indexed read. Do not promote this to a general array result fact.
        if !returns.arrays.contains_key(&target)
            && matches!(flow.returned_list_word(body), Ok(true))
        {
            returns.projections.insert(
                target,
                ProjectedReturn {
                    target: f.id,
                    fact: ArrayResultFact::List,
                    edge: None,
                    receiver: None,
                },
            );
            return;
        }
        let Ok(Some((pc, shape, receiver))) = flow.returned_word(body) else {
            return;
        };
        let fact = ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: *length,
        };
        let mut proof = ProjectedReturn {
            target: f.id,
            fact,
            edge: None,
            receiver,
        };
        match &body[pc] {
            I::MemExtended { sub_op, .. }
                if *sub_op == MemSubOpcode::NewByteArray.to_byte() && shape == Some(fact) =>
            {
                returns.projections.insert(target, proof);
            }
            I::InitMemory { .. } if shape == Some(fact) => {
                returns.projections.insert(target, proof);
            }
            I::Call { func_id, args, dst } => {
                let Ok(callee) = FunctionContext::resolve_call_in(module, f.func_id_base, *func_id)
                else {
                    return;
                };
                if callee.params.len() != usize::from(args.count)
                    || norm_return.as_ref()
                        != super::normalize_byte_array(Some(module), &callee.return_type).as_ref()
                {
                    return;
                }
                let Some(native) = selected(callee.id.0) else {
                    return;
                };
                proof.edge = Some((pc, *dst, callee.id));
                self.pending
                    .entry(native)
                    .or_default()
                    .push((target, proof));
            }
            _ => {}
        }
    }

    pub(super) fn finish(mut self, returns: &mut ArrayReturns<'ctx>) {
        // Each certified leaf enters once. A cycle cannot supply its own seed.
        let mut work: List<_> = returns.projections.keys().copied().collect();
        while let Some(callee) = work.pop() {
            let Some(users) = self.pending.remove(&callee) else {
                continue;
            };
            let source = returns.projections[&callee];
            for (caller, proof) in users {
                if proof.fact == source.fact
                    && proof.edge.is_some_and(|(_, _, id)| id == source.target)
                {
                    returns.projections.insert(caller, proof);
                    work.push(caller);
                }
            }
        }
    }
}

impl ArrayStorage {
    pub(in crate::llvm) fn admit_byte_output(
        &mut self,
        flow: &InstructionFlow,
        body: &[I],
        params: usize,
        proof: ProjectedReturn,
    ) -> Result<()> {
        if self.has_generic_access && !self.straight_line
            && proof.edge.is_none() && proof.receiver.is_none()
            && let ArrayResultFact::Packed { width: 1, float: false, count } = proof.fact
            && let Some((temp, bounds)) = flow.private_byte_output(body, params, count)?
        {
            self.private_byte_output = Some(temp);
            self.table_bounds.extend(bounds);
        }
        Ok(())
    }

    pub(in crate::llvm) fn returned_projections(
        &mut self,
        flow: &InstructionFlow,
        body: &[I],
        inputs: &mut ContainerInputs,
        selected: impl Fn(u32, u8) -> Maybe<ProjectedReturn>,
        byte_reader: impl Fn(u32, u8, usize) -> Maybe<(FunctionId, u64, super::ByteReaderKind)>,
    ) -> Result<()> {
        let reads = self.has_generic_access && !self.straight_line;
        if body.len() > 4096
            || !body.iter().any(|op| match op {
                I::GetE { .. } => reads,
                I::Ref { .. } => true,
                I::CbgrExtended { sub_op, .. } => {
                    CbgrSubOpcode::from_byte(*sub_op) == Some(CbgrSubOpcode::RefSlice)
                }
                _ => false,
            })
            || !body.iter().any(|op| matches!(op, I::Call { func_id, args, .. }
                if selected(*func_id, args.count).is_some()))
        {
            return Ok(());
        }
        let mut safe_borrows = verum_common::Set::new();
        let mut borrow_readers: Map<
            usize,
            (usize, usize, usize, FunctionId, u64, super::ByteReaderKind),
        > = Map::new();
        if body.iter().any(|op| matches!(op, I::Ref { .. })) {
            let mut packed_calls = Map::new();
            for (pc, op) in body.iter().enumerate() {
                if let I::Call { func_id, args, dst } = op
                    && let Some(producer) = selected(*func_id, args.count)
                    && let ArrayResultFact::Packed {
                        width: 1,
                        float: false,
                        count,
                    } = producer.fact
                {
                    packed_calls.insert(pc, (*dst, producer.target, count));
                }
            }
            if !packed_calls.is_empty() {
                for (ref_pc, (base, view, site, call_dst, target, consumer_pc, arg_index)) in
                    flow.packed_return_borrows(body, &packed_calls)?
                {
                    if !self.list_borrows.contains_key(&ref_pc) {
                        self.projection_calls.insert(site, (call_dst, target));
                        self.list_borrows.insert(ref_pc, (base, view));
                        if let I::Call { func_id, args, .. } = &body[consumer_pc]
                            && let Some((reader_id, reader_count, reader_kind)) =
                                byte_reader(*func_id, args.count, arg_index)
                            && reader_count == view.count
                        {
                            safe_borrows.insert(ref_pc);
                            borrow_readers.insert(
                                ref_pc,
                                (site, consumer_pc, arg_index, reader_id, reader_count, reader_kind),
                            );
                        }
                    }
                }
            }
        }
        let (projections, closed_borrows) =
            flow.returned_projection_sources_with_borrows(body, &safe_borrows)?;
        let mut relied_sites = verum_common::Set::new();
        for (pc, (reg, site)) in projections {
            let read = matches!(body[pc], I::GetE { .. });
            if read && !reads {
                continue;
            }
            let I::Call { func_id, args, dst } = &body[site] else {
                continue;
            };
            let Some(producer) = selected(*func_id, args.count) else {
                continue;
            };
            // A List header permits a checked GetE and — when the body is not
            // combining closed GetE reads across control flow (`!reads`) — a
            // slot-strided RefSlice (`layout.stride == 0`), where elements live
            // in 8-byte slots. It cannot stand in for contiguous packed bytes
            // (`layout.stride != 0`).
            if producer.fact == ArrayResultFact::List && !read {
                let slot_slice = !reads
                    && matches!(
                        &body[pc],
                        I::CbgrExtended { sub_op, operands }
                            if *sub_op == CbgrSubOpcode::RefSlice.to_byte()
                                && verum_vbc::encoding::SliceProjectionLayout::decode(operands, &mut 0)
                                    .is_ok_and(|(_, layout)| layout.stride == 0)
                    );
                if !slot_slice {
                    continue;
                }
            }
            if let Some(prior) = inputs.get(&pc)
                && *prior != (reg, Some(producer.fact))
            {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    "conflicting returned array origins".into(),
                ));
            }
            if read {
                self.closed_reads.insert(site, producer);
            }
            relied_sites.insert(site);
            self.projection_calls.insert(site, (*dst, producer.target));
            inputs.insert(pc, (reg, Some(producer.fact)));
        }
        if reads {
            for site in closed_borrows {
                let I::Call { func_id, args, dst } = &body[site] else {
                    continue;
                };
                let Some(producer) = selected(*func_id, args.count) else {
                    continue;
                };
                if !matches!(
                    producer.fact,
                    ArrayResultFact::Packed {
                        width: 1,
                        float: false,
                        ..
                    }
                ) {
                    continue;
                }
                self.closed_reads.insert(site, producer);
                self.projection_calls.insert(site, (*dst, producer.target));
                relied_sites.insert(site);
            }
        }
        for (site, consumer_pc, arg_index, reader_id, reader_count, reader_storage) in
            borrow_readers.values().copied()
        {
            if relied_sites.contains(&site) {
                if let Some(prior) = self.verified_reader_calls.get(&consumer_pc)
                    && *prior != (arg_index, reader_id, reader_count, reader_storage)
                {
                    return Err(LlvmLoweringError::UnprovenArrayStorage(
                        "conflicting verified byte reader call edge".into(),
                    ));
                }
                self.verified_reader_calls
                    .insert(consumer_pc, (arg_index, reader_id, reader_count, reader_storage));
            }
        }
        Ok(())
    }

    pub(in crate::llvm) fn selected_call_result(
        &mut self,
        site: usize,
        dst: Reg,
        fact: Maybe<ArrayResultFact>,
        selected: Maybe<&ProjectedReturn>,
    ) -> Result<()> {
        // A source instance method has a real native call edge. Register
        // its exact target for the same post-adaptation receipt check as a
        // direct call, including every forwarding edge back to the allocation.
        if self.method_reads.as_ref().is_some_and(|plan| plan.producers.contains_key(&site))
            && let Some(proof) = selected
            && let ArrayResultFact::Packed { width: 1, float: false, count } = proof.fact
        {
            if fact.is_some_and(|other| other != proof.fact)
                || self.projection_calls.contains_key(&site)
            {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    "conflicting selected method array result".into(),
                ));
            }
            self.emitted_byte_result(site, dst, count)?;
            self.projection_calls.insert(site, (dst, proof.target));
            return Ok(());
        }
        let Some(required) = self.closed_reads.get(&site) else {
            return self.call_result(dst, fact);
        };
        if selected != Some(required)
            || self.projection_calls.get(&site) != Some(&(dst, required.target))
            || fact.is_some_and(|other| other != required.fact)
        {
            return Err(LlvmLoweringError::UnprovenArrayStorage(
                "array read lost its selected call result".into(),
            ));
        }
        // Only the proven GetE inputs receive geometry. Keep the generic
        // access barrier intact for other calls, allocations and parameters.
        self.mark_array(dst);
        Ok(())
    }
}

/// A method is only a symbolic origin until the emitter supplies an
/// allocation or a selected return proof. Neither the selector nor the
/// declaration can prove the layout.
#[derive(Default)]
pub(super) struct MethodReads {
    pub(super) origins: Map<usize, (Reg, usize)>,
    producers: Map<usize, (Reg, Maybe<u64>)>,
}

impl ArrayStorage {
    pub(in crate::llvm) fn plan_method_reads(
        &mut self,
        flow: &InstructionFlow,
        body: &[I],
    ) -> Result<()> {
        if !self.has_generic_access
            || self.straight_line
            || body.len() > 4096
            || !body.iter().any(|op| matches!(op, I::CallM { .. }))
            || !body.iter().any(|op| matches!(op, I::GetE { .. }))
        {
            return Ok(());
        }
        let origins = flow.method_read_sources(body)?;
        if origins.is_empty() {
            return Ok(());
        }
        let mut producers = Map::new();
        for &(_, site) in origins.values() {
            let I::CallM { dst, .. } = body[site] else {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    "expected a method result at the array producer".into(),
                ));
            };
            producers.insert(site, (dst, None));
        }
        self.method_reads = Some(Box::new(MethodReads { origins, producers }));
        Ok(())
    }

    /// An emitted allocation or a selected body with a mandatory native
    /// receipt supplies the count. Never publish it as a register-wide fact.
    pub(in crate::llvm) fn emitted_byte_result(
        &mut self,
        pc: usize,
        dst: Reg,
        count: u64,
    ) -> Result<()> {
        let Some((expected, emitted)) = self
            .method_reads
            .as_mut()
            .and_then(|plan| plan.producers.get_mut(&pc))
        else {
            return self.call_result(
                dst,
                Some(ArrayResultFact::Packed {
                    width: 1,
                    float: false,
                    count,
                }),
            );
        };
        if *expected != dst || emitted.is_some() || count == 0 {
            return Err(LlvmLoweringError::UnprovenArrayStorage(
                "unexpected native byte array producer".into(),
            ));
        }
        *emitted = Some(count);
        self.mark_array(dst);
        Ok(())
    }

    pub(in crate::llvm) fn select_projection(
        &mut self,
        pc: usize,
        op: &I,
        mut input: Maybe<(Reg, Maybe<ArrayResultFact>)>,
    ) -> Result<()> {
        if let Some(plan) = &self.method_reads
            && let Some(&(source, site)) = plan.origins.get(&pc)
            && let Some(&(_, Some(count))) = plan.producers.get(&site)
        {
            if !matches!(op, I::GetE { arr, .. } if *arr == source)
                || input.is_some()
                || self.byte_reads.contains_key(&source)
            {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    "conflicting method result at array read".into(),
                ));
            }
            input = Some((
                source,
                Some(ArrayResultFact::Packed {
                    width: 1,
                    float: false,
                    count,
                }),
            ));
        }
        self.set_projection(input);
        Ok(())
    }
}
