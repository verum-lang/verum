//! T6652. Bind the linked VBC ownership proof to the final physical call.
//! A plan describes two mutually exclusive transfer points in a frozen IR.
//! No wrapper is retired by this diagnostic.
use super::{
    NativeCallAuthority, NativeCallReceipt, ReferenceSite, ReferenceSiteKind as Site, ResultView,
    preserves_address_word,
};
use crate::llvm::object_storage;
use verum_common::{
    List, Map, Maybe, Set, Text,
    layout::{
        OBJECT_HEADER_SIZE_OFFSET, VALUE_SLOT_SIZE, VARIANT_PAYLOAD_OFFSET, VARIANT_TAG_OFFSET,
    },
    well_known_types::{maybe_none_tag, maybe_success_tag},
};
use verum_llvm::{
    basic_block::BasicBlock,
    module::Module,
    targets::TargetMachine,
    values::{
        BasicValue, BasicValueEnum, CallSiteValue, FunctionValue, InstructionOpcode as Op,
        InstructionValue, PhiValue,
    },
};
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, TypeId, VbcFunction, VbcModule,
    iteration_step::{PrivateScalarStep, private_scalar_step},
};

type Calls<'ctx> = Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>;

// Only a prefilter. The VBC proof separately decodes canonical instructions
// and proves dispatch, all producer returns, aliases and both continuations.
fn wire<'a>(module: &'a VbcModule, f: &FunctionDescriptor) -> Maybe<&'a [u8]> {
    let bytes = f.bytecode_length as usize;
    if bytes == 0 || bytes > 16384 {
        return None;
    }
    module
        .bytecode
        .get(f.bytecode_offset as usize..)?
        .get(..bytes)
}

#[derive(Debug)]
pub(super) struct Positions {
    wire: blake3::Hash,
    width: u16,
    starts: Map<usize, usize>,
    calls: Set<usize>,
}

pub(in crate::llvm) struct Emission(Positions);

impl Emission {
    pub(in crate::llvm) fn begin(
        module: &VbcModule,
        source: &VbcFunction,
        mirror: Maybe<usize>,
    ) -> Maybe<Self> {
        let code = source.instructions.as_slice();
        if mirror.is_some() || code.len() > 2048 {
            return None;
        }
        let calls: Set<_> = code
            .windows(4)
            .enumerate()
            .filter_map(|(pc, window)| {
                matches!(
                    window,
                    [
                        I::CallM { .. },
                        I::IsVar { .. },
                        I::JmpIf { .. },
                        I::GetVariantData { .. }
                    ]
                )
                .then_some(pc)
            })
            .collect();
        if calls.is_empty()
            && !code
                .iter()
                .any(|op| matches!(op, I::MakeVariantTyped { .. }))
        {
            return None;
        }
        let f = module.get_function(source.descriptor.id)?;
        let raw = wire(module, f)?;
        if f.id != source.descriptor.id
            || f.register_count != source.descriptor.register_count
            || f.instructions.as_deref()? != code
            || verum_vbc::bytecode::decode_relocatable(raw)
                .ok()?
                .as_slice()
                != code
        {
            return None;
        }
        Some(Self(Positions {
            wire: blake3::hash(raw),
            width: f.register_count,
            starts: Map::new(),
            calls,
        }))
    }

    pub(in crate::llvm) fn record(&mut self, pc: usize, op: &I, block: Maybe<BasicBlock<'_>>) {
        if let Some(block) = block
            && matches!(
                op,
                I::MakeVariantTyped { .. }
                    | I::CallM { .. }
                    | I::JmpIf { .. }
                    | I::GetVariantData { .. }
                    | I::DropTyped { .. }
                    | I::DropRef { .. }
            )
        {
            self.0.starts.insert(pc, block.as_mut_ptr() as usize);
        }
    }

    // The orphan sweep may have deleted blocks. Convert opaque identities to
    // ordinals while the surviving body is captured, never retain raw handles.
    fn finish(mut self, function: FunctionValue<'_>) -> Positions {
        let indices: Map<_, _> = function
            .get_basic_blocks()
            .into_iter()
            .enumerate()
            .map(|(i, block)| (block.as_mut_ptr() as usize, i))
            .collect();
        self.0.starts.retain(|_, key| {
            if let Some(index) = indices.get(key) {
                *key = *index;
                true
            } else {
                false
            }
        });
        self.0
    }
}

struct Body<'a, 'ctx> {
    id: FunctionId,
    code: &'a [I],
    starts: &'a Map<usize, usize>,
    blocks: List<BasicBlock<'ctx>>,
}

impl<'a, 'ctx> Body<'a, 'ctx> {
    fn start(&self, pc: usize) -> Maybe<BasicBlock<'ctx>> {
        self.blocks.get(*self.starts.get(&pc)?).copied()
    }
}

fn operand(op: InstructionValue<'_>, index: u32) -> Maybe<InstructionValue<'_>> {
    op.get_operand(index)?.value()?.as_instruction_value()
}

fn integer(op: InstructionValue<'_>, index: u32, width: u32) -> Maybe<u64> {
    let BasicValueEnum::IntValue(value) = op.get_operand(index)?.value()? else {
        return None;
    };
    (value.get_type().get_bit_width() == width).then_some(())?;
    value.get_zero_extended_constant()
}

fn branches(block: BasicBlock<'_>) -> Maybe<(BasicBlock<'_>, BasicBlock<'_>)> {
    let branch = block.get_terminator()?;
    (branch.get_opcode() == Op::CondBr).then_some(())?;
    Some((
        branch.get_operand(1)?.block()?,
        branch.get_operand(2)?.block()?,
    ))
}

fn unique<T>(mut items: impl Iterator<Item = T>) -> Maybe<T> {
    let only = items.next()?;
    items.next().is_none().then_some(only)
}

// Complete native allocation extent. A narrow source integer still occupies
// a full Value slot. The separate header receipt is always a u32.
fn extent(fields: u32) -> Maybe<u64> {
    VARIANT_PAYLOAD_OFFSET.checked_add(VALUE_SLOT_SIZE.checked_mul(u64::from(fields))?)
}

fn constructors<'ctx>(module: &Module<'ctx>, body: &Body<'_, 'ctx>) -> Maybe<TypeId> {
    let allocator = module.get_function("verum_checked_malloc")?;
    let mut owner = None;
    let mut variants = [false; 2];
    for (pc, op) in body.code.iter().enumerate() {
        let I::MakeVariantTyped {
            type_id,
            tag,
            field_count,
            ..
        } = *op
        else {
            continue;
        };
        if owner
            .replace(TypeId(type_id))
            .is_some_and(|previous| previous.0 != type_id)
            || !((field_count == 0 && tag == maybe_none_tag())
                || (field_count == 1 && tag == maybe_success_tag()))
        {
            return None;
        }
        let bytes = extent(field_count)?;
        let (receipt_offset, receipt) = object_storage::exact_os_receipt(bytes).ok()?;
        let block = body.start(pc)?;
        let allocation = unique(block.get_instructions().filter(|instruction| {
            CallSiteValue::try_from(*instruction)
                .ok()
                .and_then(|call| call.get_called_fn_value())
                == Some(allocator)
        }))?;
        if integer(allocation, 0, 64)? != bytes {
            return None;
        }
        let (_, initialized) = branches(block)?;
        for (offset, expected) in [
            (0, u64::from(type_id)),
            (VARIANT_TAG_OFFSET, u64::from(tag)),
            (OBJECT_HEADER_SIZE_OFFSET, bytes),
            (receipt_offset, u64::from(receipt)),
        ] {
            let store = unique(initialized.get_instructions().filter(|&op| {
                if op.get_opcode() != Op::Store {
                    return false;
                }
                let Some(address) = operand(op, 1) else {
                    return false;
                };
                if offset == 0 {
                    return address == allocation;
                }
                address.get_opcode() == Op::GetElementPtr
                    && operand(address, 0) == Some(allocation)
                    && integer(address, 1, 64) == Some(offset)
            }))?;
            if integer(store, 0, 32)? != expected {
                return None;
            }
        }
        variants[field_count as usize] = true;
    }
    if variants != [true; 2] {
        return None;
    }
    owner
}

/// The terminal release belongs on the true edge only. The present release
/// follows the payload store, before the next instruction's optional tick.
pub(in crate::llvm) struct Retirement<'ctx> {
    pub(in crate::llvm) caller: FunctionId,
    pub(in crate::llvm) producer: FunctionId,
    pub(in crate::llvm) owner: TypeId,
    pub(in crate::llvm) call_pc: usize,
    pub(in crate::llvm) proof: PrivateScalarStep,
    pub(in crate::llvm) result: BasicValueEnum<'ctx>,
    pub(in crate::llvm) branch: InstructionValue<'ctx>,
    pub(in crate::llvm) transfer: InstructionValue<'ctx>,
}

fn read_slot<'ctx>(anchor: InstructionValue<'ctx>) -> Maybe<InstructionValue<'ctx>> {
    // reference_value_view emits a word identity. A rewritten view must
    // never count as reading the original object.
    if anchor.get_opcode() != Op::Add || integer(anchor, 1, 64)? != 0 {
        return None;
    }
    let word = operand(anchor, 0)?;
    let slot = operand(word, 0)?;
    (word.get_opcode() == Op::Load && slot.get_opcode() == Op::Alloca).then_some(slot)
}

fn field_read<'ctx>(
    read: InstructionValue<'ctx>,
    anchor: InstructionValue<'ctx>,
    offset: u64,
) -> Maybe<()> {
    if read.get_opcode() != Op::Load {
        return None;
    }
    let gep = operand(read, 0)?;
    if gep.get_opcode() != Op::GetElementPtr || integer(gep, 1, 64)? != offset {
        return None;
    }
    let pointer = operand(gep, 0)?;
    (pointer.get_opcode() == Op::IntToPtr && operand(pointer, 0)? == anchor).then_some(())
}

fn stored<'ctx>(
    block: BasicBlock<'ctx>,
    value: BasicValueEnum<'ctx>,
) -> Maybe<InstructionValue<'ctx>> {
    unique(block.get_instructions().filter(|op| {
        op.get_opcode() == Op::Store && op.get_operand(0).and_then(|o| o.value()) == Some(value)
    }))
}

fn consumer<'ctx>(
    body: &Body<'_, 'ctx>,
    producer: FunctionId,
    owner: TypeId,
    proof: PrivateScalarStep,
    edge: &NativeCallReceipt<'ctx>,
    sites: &[ReferenceSite<'ctx>],
    machine: &TargetMachine,
) -> Maybe<Retirement<'ctx>> {
    let pc = edge.instruction;
    let I::CallM { dst, receiver, .. } = *body.code.get(pc)? else {
        return None;
    };
    if proof.result != dst
        || edge.destination != dst.0
        || edge.arguments.len() != 1
        || edge.arguments[0].carrier_register()? != receiver
        || edge.result_view != ResultView::Word
    {
        return None;
    }
    let result = edge.result?;
    let raw = edge.call.try_as_basic_value().basic()?;
    if raw != result && !preserves_address_word(raw.into(), result.into(), Some(machine)) {
        return None;
    }
    let start = body.start(pc)?;
    let projected = body.start(proof.projection)?;
    let I::GetVariantData { dst: item, .. } = *body.code.get(proof.projection)? else {
        return None;
    };
    let input = |index| {
        unique(
            sites
                .iter()
                .filter(|site| site.instruction == index && site.kind == Site::ValueInput(dst.0)),
        )?
        .anchor
    };
    let test = input(pc + 1)?;
    let payload = input(proof.projection)?;
    let slot = read_slot(test)?;
    if raw.as_instruction_value()?.get_parent()? != start
        || test.get_parent()? != start
        || payload.get_parent()? != projected
        || read_slot(payload)? != slot
        || operand(stored(start, result)?, 1)? != slot
        || sites
            .iter()
            .any(|s| s.instruction == pc && matches!(s.kind, Site::ObjectMethodArms { .. }))
    {
        return None;
    }
    unique(sites.iter().filter(|site| {
        site.instruction == proof.projection
            && site.kind
                == Site::PayloadOutput {
                    register: item.0,
                    raw_word: true,
                }
    }))?;

    // Verify the emitted comparison and its condition slot, including the
    // null arm. Never attach a cleanup to the destination shared with break.
    let I::JmpIf { offset, .. } = *body.code.get(proof.none_branch)? else {
        return None;
    };
    let cleanup = proof.none_branch.checked_add_signed(offset as isize)?;
    let tested = body.start(proof.none_branch)?;
    let (empty, present) = branches(tested)?;
    if empty != body.start(cleanup)? || projected != present || empty == present {
        return None;
    }
    let (null, nonnull) = branches(start)?;
    let phi = PhiValue::try_from(tested.get_first_instruction()?).ok()?;
    if phi.count_incoming() != 2 {
        return None;
    }
    let (matched, _) = phi.get_incomings().find(|(_, b)| *b == nonnull)?;
    let (on_null, _) = phi.get_incomings().find(|(_, b)| *b == null)?;
    let BasicValueEnum::IntValue(on_null) = on_null else {
        return None;
    };
    let extension = matched.as_instruction_value()?;
    if on_null.get_zero_extended_constant()? != 1 || extension.get_opcode() != Op::ZExt {
        return None;
    }
    let compare = operand(extension, 0)?;
    if compare.get_icmp_predicate()? != verum_llvm::IntPredicate::EQ
        || integer(compare, 1, 32)? != u64::from(maybe_none_tag())
    {
        return None;
    }
    field_read(operand(compare, 0)?, test, VARIANT_TAG_OFFSET)?;
    let branch = tested.get_terminator()?;
    let condition = operand(branch, 0)?;
    let predicate = operand(condition, 0)?;
    let bool_slot = operand(stored(tested, phi.as_basic_value())?, 1)?;
    if condition.get_icmp_predicate()? != verum_llvm::IntPredicate::NE
        || integer(condition, 1, 64)? != 0
        || predicate.get_opcode() != Op::Load
        || operand(predicate, 0)? != bool_slot
        || bool_slot == slot
    {
        return None;
    }

    let (merged, loaded) = branches(projected)?;
    let word = PhiValue::try_from(merged.get_first_instruction()?).ok()?;
    if word.count_incoming() != 2 {
        return None;
    }
    let (value, _) = word.get_incomings().find(|(_, block)| *block == loaded)?;
    let BasicValueEnum::IntValue(value) = value else {
        return None;
    };
    if u64::from(value.get_type().get_bit_width()) != VALUE_SLOT_SIZE * 8 {
        return None;
    }
    field_read(
        value.as_instruction_value()?,
        payload,
        VARIANT_PAYLOAD_OFFSET,
    )?;
    let transfer = stored(merged, word.as_basic_value())?;
    if operand(transfer, 1)? == slot || transfer.get_next_instruction().is_none() {
        return None;
    }
    Some(Retirement {
        caller: body.id,
        producer,
        owner,
        call_pc: pc,
        proof,
        result,
        branch,
        transfer,
    })
}

impl<'ctx> NativeCallAuthority<'ctx> {
    pub(in crate::llvm) fn capture_iteration(
        &mut self,
        id: u32,
        function: FunctionValue<'ctx>,
        calls: List<NativeCallReceipt<'ctx>>,
        sites: List<ReferenceSite<'ctx>>,
        emission: Maybe<Emission>,
    ) {
        let instance = self.next_instance;
        self.capture(id, function, calls, sites);
        if let Some(emission) = emission
            && self.next_instance != instance
        {
            let name: Text = function.get_name().to_string_lossy().as_ref().into();
            if let Some(body) = self.bodies.get_mut(&name)
                && body.instance == instance
                && body.function == function
            {
                body.iteration = Some(emission.finish(function));
            }
        }
    }

    /// Called once after reference rewrites. Use the previous snapshot only
    /// for numeric filtering: even an identical re-emission may have deleted
    /// every LLVM instruction that the original snapshot referred to.
    pub(in crate::llvm) fn iteration_plan(
        &self,
        module: &Module<'ctx>,
        vbc: &VbcModule,
        previous: &Calls<'ctx>,
        target: Maybe<&TargetMachine>,
    ) -> List<Retirement<'ctx>> {
        let mut plans = List::new();
        let Some(machine) = target else { return plans };
        if u64::from(machine.get_target_data().get_pointer_byte_size(None)) != VALUE_SLOT_SIZE {
            return plans;
        }
        let mut selected = Set::new();
        for source in self.bodies.values() {
            let Some(marks) = source.iteration.as_ref() else {
                continue;
            };
            let Some(edges) = previous.get(&source.instance) else {
                continue;
            };
            for (target, call) in edges {
                if marks.calls.contains(&call.instruction) {
                    selected.insert(source.instance);
                    selected.insert(*target);
                }
            }
        }
        if selected.is_empty() {
            return plans;
        }
        let live = self.resolve_selected(module, |instance| selected.contains(&instance));
        let sites = self.resolve_reference_sites(&live);
        let bodies: Map<_, _> = self
            .bodies
            .values()
            .filter_map(|source| {
                live.get(&source.instance)?;
                let marks = source.iteration.as_ref()?;
                let f = vbc.get_function(source.declaration)?;
                if f.register_count != marks.width || blake3::hash(wire(vbc, f)?) != marks.wire {
                    return None;
                }
                Some((
                    source.instance,
                    Body {
                        id: source.declaration,
                        code: f.instructions.as_deref()?,
                        starts: &marks.starts,
                        blocks: source.function.get_basic_blocks().into(),
                    },
                ))
            })
            .collect();
        let mut checked = Map::new();
        let mut budget = 1_000_000usize;
        let mut sources: List<_> = live.keys().copied().collect();
        sources.sort_unstable();
        for source in sources {
            let Some(body) = bodies.get(&source) else {
                continue;
            };
            let Some(reads) = sites.get(&source) else {
                continue;
            };
            let edges = &live[&source];
            let mut seen = Set::new();
            let mut multiple = Set::new();
            for (_, edge) in edges {
                if !seen.insert(edge.instruction) {
                    multiple.insert(edge.instruction);
                }
            }
            for (target, edge) in edges {
                let pc = edge.instruction;
                if multiple.contains(&pc)
                    || !matches!(body.code.get(pc), Some(I::CallM { .. }))
                    || !matches!(body.code.get(pc + 1), Some(I::IsVar { .. }))
                {
                    continue;
                }
                let Some(callee) = bodies.get(target) else {
                    continue;
                };
                let Some(left) =
                    budget.checked_sub(body.code.len() + callee.code.len() + reads.len())
                else {
                    return plans;
                };
                budget = left;
                let proof = match private_scalar_step(vbc, body.id, pc, callee.id) {
                    Ok(proof) => proof,
                    Err(reason) => {
                        tracing::trace!(caller = ?body.id, call_ordinal = pc, producer = ?callee.id,
                            ?reason, "iterator result remains owned by its ordinary path");
                        continue;
                    }
                };
                let Some(owner) = *checked
                    .entry(*target)
                    .or_insert_with(|| constructors(module, callee))
                else {
                    continue;
                };
                if let Some(plan) = consumer(body, callee.id, owner, proof, edge, reads, machine) {
                    plans.push(plan);
                }
            }
        }
        plans
    }
}
