//! Array storage follows the selected allocation or callable. Slice parameters
//! use their own ABI, and range projections can carry a proven producer across
//! native basic blocks.
mod byte_borrows;
pub(in crate::llvm) mod byte_copies;
mod fresh_results;
mod list_copies;
mod packed_returns;
pub(in crate::llvm) mod private_reads;
pub(in crate::llvm) mod scalar_lists;
pub(in crate::llvm) mod sealed_fields;
#[path = "array_storage/operands.rs"]
pub(in crate::llvm) mod operands;

use verum_common::{Map, Maybe, Set};
use verum_llvm::values::FunctionValue;
use verum_vbc::{
    array_storage::{ArrayResultFact, ArrayResultFacts, straight_line_array_return},
    instruction::{Instruction, MemSubOpcode, Reg},
    module::VbcModule,
    types::TypeRef,
};

use super::error::{LlvmLoweringError, Result};

pub(super) type ContainerInputs = Map<usize, (Reg, Maybe<ArrayResultFact>)>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SelectedContainer {
    Text,
    LocalList,
    /// An immutable view selected from a List field. Only its separation
    /// from packed array data is known, never a static stride or length.
    SharedListView,
    FreshPacked(ArrayResultFact),
    ByteCopy(byte_copies::ByteCopy),
    Array(ArrayResultFact),
    /// A selected array register was reused for integer arithmetic. Only
    /// a subsequent container use conflicts with this new scalar value.
    ReplacedByInteger,
}

/// Missing evidence permits another independent proof. A concrete conflict
/// must stop lowering even if an unrelated producer has a valid storage proof.
#[derive(Default)]
pub(super) struct SelectedInputs {
    pub inputs: Maybe<ContainerInputs>,
    pub conflict: Maybe<(usize, Reg, &'static str)>,
}

impl SelectedInputs {
    pub(super) fn checked(self) -> Result<Maybe<ContainerInputs>> {
        if let Some((pc, reg, reason)) = self.conflict {
            return Err(LlvmLoweringError::UnprovenArrayStorage(
                format!("at VBC instruction {pc}: {reason} in r{}", reg.0).into(),
            ));
        }
        Ok(self.inputs)
    }
}

pub(super) const SELECTION_LIMIT: usize = 4096;

/// Only the pass outcome escapes the ordinary analysis. No per-register
/// diagnostic map, second traversal, or wire processing on success.
#[derive(Debug, Default)]
pub(super) enum SelectionStatus {
    #[default]
    Other,
    Incomplete,
}

pub(super) enum SelectionEvent<'a> {
    Unproved(Reg),
    Clear(&'a Map<Reg, SelectedContainer>, &'static str),
    Killed(Reg, &'static str),
    Defined(Reg),
}

#[derive(Clone, Copy, Default)]
enum RegisterEvent {
    #[default]
    None,
    Defined,
    Lost(&'static str),
}

/// A cleanup on an early return may precede an access in the file but
/// cannot reach it. Propagate only the ordinal of a possible barrier
/// through the same CFG, dropping it on a new selected definition.
fn reaching_barrier(
    flow: &super::vbc_lowering::instruction_flow::InstructionFlow,
    body: &[Instruction],
    events: &[RegisterEvent],
    gap: usize,
) -> Maybe<(usize, &'static str)> {
    let mut observed: Maybe<usize> = None;
    let earlier = |a: Maybe<usize>, b: Maybe<usize>| match (a, b) {
        (Some(a), Some(b)) => Some(a.min(b)),
        _ => a.or(b),
    };
    flow.propagate(
        body, None, &None,
        |block, current| {
            for at in block {
                if at == gap { observed = earlier(observed, *current); }
                match events[at] {
                    RegisterEvent::None => {}
                    RegisterEvent::Defined => *current = None,
                    RegisterEvent::Lost(_) => *current = earlier(*current, Some(at)),
                }
            }
        },
        |previous, incoming| {
            let old = *previous;
            *previous = earlier(old, *incoming);
            *previous != old
        },
    ).ok()?;
    let at = observed?;
    let RegisterEvent::Lost(why) = events[at] else { return None; };
    Some((at, why))
}

/// Wire bytes can be absent or stale after specialization. Use the bounded
/// decoder and check all relocated instructions, including jump destinations.
/// Do not encode a potentially invalid in-memory body to invent offsets.
fn matching_offsets(body: &[Instruction], wire: &[u8]) -> Maybe<verum_common::List<usize>> {
    use verum_vbc::bytecode::{decode_instruction, decode_relocatable};
    if wire.len() > 128 * 1024 || body.len() > SELECTION_LIMIT { return None; }
    let mut offsets = verum_common::List::new();
    let mut byte = 0;
    for _ in body {
        offsets.push(byte);
        decode_instruction(wire, &mut byte).ok()?;
    }
    if byte != wire.len() || decode_relocatable(wire).ok()?.as_slice() != body { return None; }
    Some(offsets)
}

impl SelectionStatus {
    fn check(&mut self, attempt: SelectedInputs) -> Result<Maybe<ContainerInputs>> {
        let inputs = attempt.checked()?;
        if inputs.is_none() { *self = Self::Incomplete; }
        Ok(inputs)
    }

    #[cold]
    pub(super) fn explain(
        &self,
        error: LlvmLoweringError,
        pc: usize,
        body: &[Instruction],
        wire: Maybe<&[u8]>,
        flow: &super::vbc_lowering::instruction_flow::InstructionFlow,
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
    ) -> LlvmLoweringError {
        use Instruction as I;
        let Some(reg) = body.get(pc).and_then(generic_container) else { return error; };
        let LlvmLoweringError::UnprovenArrayStorage(reason) = error else { return error; };
        let offsets = wire.and_then(|bytes| matching_offsets(body, bytes));
        let location = |pc: usize| match offsets.as_ref().and_then(|offsets| offsets.get(pc)) {
            Some(byte) => format!("ordinal {pc} (wire byte +{byte})"),
            None => format!("ordinal {pc}"),
        };
        let mut message = format!("{reason} at VBC {}", location(pc));
        if matches!(self, Self::Incomplete) {
            if body.len() > SELECTION_LIMIT {
                message.push_str(&format!(
                    ", selected-container analysis skipped: {} instructions exceed {SELECTION_LIMIT}",
                    body.len()
                ));
            } else {
                // Revisit only this failed analysis with its original selector.
                // The replay cannot supply inputs to lowering. CFG visits need
                // not follow wire order; report the least observed ordinal.
                let mut first_gap: Maybe<(usize, Reg)> = None;
                let mut events = verum_common::List::from_elem(RegisterEvent::None, body.len());
                let mut gap: Maybe<usize> = None;
                let observation = flow.observe_selected_containers(body, selected, |at, event| {
                    let why = match event {
                        SelectionEvent::Unproved(owner) => {
                            if first_gap.is_none_or(|(prev, _)| at < prev) {
                                first_gap = Some((at, owner));
                            }
                            if owner == reg { gap = Some(gap.map_or(at, |prev| at.min(prev))); }
                            return;
                        }
                        SelectionEvent::Clear(live, why) if live.contains_key(&reg) => why,
                        SelectionEvent::Killed(owner, why) if owner == reg => why,
                        SelectionEvent::Defined(owner) if owner == reg => {
                            events[at] = RegisterEvent::Defined;
                            return;
                        }
                        _ => return,
                    };
                    events[at] = RegisterEvent::Lost(why);
                });
                let site = |at: usize| {
                    let name = match body[at] {
                        I::GetE { .. } => "GetE",
                        I::SetE { .. } => "SetE",
                        I::Len { .. } => "Len",
                        I::New { .. } => "New",
                        I::NewList { .. } => "NewList",
                        I::Mov { .. } => "Mov",
                        I::Call { .. } => "Call",
                        I::CallM { .. } => "CallM",
                        I::RefMut { .. } => "RefMut",
                        I::Ref { .. } => "Ref",
                        I::DropTyped { .. } => "DropTyped",
                        I::CloneTyped { .. } => "CloneTyped",
                        I::TextExtended { .. } => "TextExtended",
                        _ => "operation",
                    };
                    format!("{name} at {}", location(at))
                };
                if let Ok(SelectedInputs { inputs: None, conflict: None }) = observation
                    && let Some((first, owner)) = first_gap
                {
                    message.push_str(&format!(
                        ", selected-container analysis first unproved r{}: {}", owner.0, site(first)
                    ));
                    if let Some((at, why)) = gap.and_then(|gap| reaching_barrier(flow, body, &events, gap)) {
                        message.push_str(&format!(
                            ", first observed barrier for r{}: {} ({why})", reg.0, site(at)
                        ));
                    }
                    if let Some(at) = gap && reg != owner {
                        message.push_str(&format!(", first unproved r{}: {}", reg.0, site(at)));
                    }
                }
            }
        }
        LlvmLoweringError::UnprovenArrayStorage(message.into())
    }
}

#[derive(Default)]
pub(super) struct ArrayReturns<'ctx> {
    pub repeated: Map<FunctionValue<'ctx>, (private_reads::Repeat, Set<(usize, Reg)>)>,
    pub private_lists: Map<FunctionValue<'ctx>, verum_vbc::module::FunctionId>,
    pub identities: Map<FunctionValue<'ctx>, verum_vbc::module::FunctionId>,
    pub integer_methods: Map<FunctionValue<'ctx>, verum_vbc::module::FunctionId>,
    /// These results prove storage only at a selected projection or read.
    pub projections: Map<FunctionValue<'ctx>, packed_returns::ProjectedReturn>,
    pub arrays: Map<FunctionValue<'ctx>, ArrayResultFact>,
    pub scalar_lists: Map<FunctionValue<'ctx>, scalar_lists::ScalarList>,
    pub list_reads: Map<FunctionValue<'ctx>, Set<Reg>>,
    /// Pure, direct constructors that cannot consume a preceding borrow.
    pub literal_bytes: Map<FunctionValue<'ctx>, verum_vbc::module::FunctionId>,
    pub copies: Map<FunctionValue<'ctx>, byte_copies::ByteCopy>,
    /// Result comes from an unescaped allocation on every normal return.
    pub fresh_packed: Set<FunctionValue<'ctx>>,
    pub text: Set<u32>,
    pub shared_list_views: Map<FunctionValue<'ctx>, verum_vbc::module::FunctionId>,
    /// Closed-world concrete record `[Byte; N]` fields proven packed everywhere.
    pub sealed_record_fields: sealed_fields::SealedRecordFields,
    /// Selected source callees proven by `byte_borrows::reads` to perform only
    /// read-only `GetE` on Cell(1) `[Byte; count]` parameters.
    pub byte_readers: Map<FunctionValue<'ctx>, (verum_vbc::module::FunctionId, Map<usize, u64>)>,
    /// Selected source callees proven by `byte_borrows::slice_readers` to read
    /// `[Byte; count]` parameters solely via in-bounds shared stride-1 `RefSlice`.
    pub slice_byte_readers:
        Map<FunctionValue<'ctx>, (verum_vbc::module::FunctionId, Map<usize, u64>)>,
}

/// Direct Text extent queries read the Text header. In mixed bodies
/// their receiver requires the same storage proof as a dynamic Text Len.
/// Only an exact instruction can contribute to that proof.
pub(super) fn text_extent_registers(instruction: &Instruction) -> Maybe<[Reg; 2]> {
    use verum_vbc::instruction::TextSubOpcode as TextOp;
    let Instruction::TextExtended { sub_op, operands } = instruction else {
        return None;
    };
    match TextOp::from_byte(*sub_op)? {
        TextOp::ByteLen | TextOp::IsEmpty | TextOp::Capacity => {
            super::instruction::exact_operand_registers(operands).ok()
        }
        _ => None,
    }
}

fn generic_container(instruction: &Instruction) -> Maybe<Reg> {
    match instruction {
        Instruction::GetE { arr, .. } | Instruction::SetE { arr, .. }
        | Instruction::Len { arr, .. } => Some(*arr),
        _ => text_extent_registers(instruction).map(|[_, src]| src),
    }
}

/// A parameter or a local allocation can block admission because of an unrelated, unproved
/// local access. These are decoded ordinals, never active execution PCs.
/// Keep this temporary witness off the persistent FunctionContext.
#[derive(Default)]
pub(super) struct AccessReport {
    blocked: Maybe<usize>,
    deferred: Maybe<usize>,
}

impl AccessReport {
    pub(super) fn describe(&self, body: &[Instruction], inputs: &ContainerInputs) -> verum_common::Text {
        let site = |pc: usize| {
            let Some((op, register)) = body.get(pc)
                .and_then(|op| generic_container(op).map(|reg| (op, reg)))
            else {
                return format!("missing container at VBC ordinal {pc}");
            };
            let name = match op {
                Instruction::GetE { .. } => "GetE",
                Instruction::SetE { .. } => "SetE",
                Instruction::Len { .. } => "Len",
                _ => "Text extent",
            };
            let mut result = format!("{name} r{} at VBC ordinal {pc}", register.0);
            match inputs.get(&pc) {
                Some((actual, _)) if *actual != register => {
                    result.push_str(&format!(" (input refers to r{})", actual.0));
                }
                Some((_, None)) => result.push_str(" (unknown layout)"),
                _ => {}
            }
            result
        };
        match (self.blocked, self.deferred) {
            (Some(pc), Some(read)) => format!(
                ", unproved operand {}, first deferred read {}", site(pc), site(read)
            ).into(),
            (Some(pc), None) => format!(", unproved operand {}", site(pc)).into(),
            (None, Some(read)) => format!(
                ", slice-move proof failed for reads starting with {}", site(read)
            ).into(),
            (None, None) => verum_common::Text::new(),
        }
    }
}

/// An independent slice argument already has the native slice ABI. It cannot
/// denote a local fixed-array allocation when no path can rebind or address
/// its parameter slot. Check the entire body, including backedges.
fn only_stable_slice_operands(body: &[Instruction], parameters: &[verum_vbc::module::ParamDescriptor]) -> bool {
    let mut inputs = Set::new();
    for register in body.iter().filter_map(generic_container) {
        let Some(parameter) = parameters.get(usize::from(register.0)) else { return false; };
        let ty = &parameter.type_ref;
        if !matches!(ty, TypeRef::Slice(_))
            && !matches!(ty, TypeRef::Reference { inner, .. } if matches!(inner.as_ref(), TypeRef::Slice(_)))
        {
            return false;
        }
        inputs.insert(register);
        if inputs.len() > 64 { return false; }
    }
    if inputs.is_empty() { return false; }
    body.iter().all(|op| match op {
        // These instructions only change the active handler or transfer control.
        // Every instruction in the handler still undergoes the same operand check.
        Instruction::TryBegin { .. } | Instruction::TryEnd | Instruction::RethrowException => true,
        _ => operands::Operands::decode(op)
            .is_some_and(|operands| operands.preserves_slice_parameters(&inputs)),
    })
}

/// Unfold transparent fixed byte-array aliases (`type Alias is [Byte; N]`)
/// with bounded cycle/node guards. Nominal aliases carrying a `source_declaration`
/// or affine/linear discipline are never unfolded (T5575).
pub(in crate::llvm) fn resolve_transparent_byte_array(
    module: &VbcModule,
    ty: &TypeRef,
) -> Option<TypeRef> {
    use verum_vbc::mono::TypeSubstitution;
    use verum_vbc::types::{TypeId, TypeKind};
    let mut current = ty.clone();
    let mut visited = Set::new();
    for _ in 0..32 {
        match current {
            TypeRef::Array { ref element, length }
                if **element == TypeRef::Concrete(TypeId::U8) && length > 0 =>
            {
                return Some(current);
            }
            TypeRef::Concrete(id) => {
                if !visited.insert(id) {
                    return None;
                }
                let desc = module.get_type(id)?;
                if desc.id != id
                    || desc.kind != TypeKind::Alias
                    || desc.source_declaration.is_some()
                    || !desc.type_params.is_empty()
                    || matches!(
                        desc.resource_discipline,
                        verum_common::ResourceDiscipline::Affine
                            | verum_common::ResourceDiscipline::Linear
                    )
                {
                    return None;
                }
                current = desc.alias_target.as_ref()?.clone();
            }
            TypeRef::Instantiated { base, ref args } => {
                if !visited.insert(base) {
                    return None;
                }
                let desc = module.get_type(base)?;
                if desc.id != base
                    || desc.kind != TypeKind::Alias
                    || desc.source_declaration.is_some()
                    || desc.type_params.len() != args.len()
                    || matches!(
                        desc.resource_discipline,
                        verum_common::ResourceDiscipline::Affine
                            | verum_common::ResourceDiscipline::Linear
                    )
                {
                    return None;
                }
                let subst = TypeSubstitution::new(&desc.type_params, args);
                current = subst.apply(desc.alias_target.as_ref()?).ok()?;
            }
            _ => return None,
        }
    }
    None
}

/// Normalize transparent `[Byte; N]` aliases to their underlying `TypeRef::Array`,
/// leaving every other type unchanged (T5575).
pub(in crate::llvm) fn normalize_byte_array<'a>(
    module: Option<&VbcModule>,
    ty: &'a TypeRef,
) -> std::borrow::Cow<'a, TypeRef> {
    if let Some(m) = module
        && let Some(resolved) = resolve_transparent_byte_array(m, ty)
    {
        return std::borrow::Cow::Owned(resolved);
    }
    std::borrow::Cow::Borrowed(ty)
}

/// The backend's existing function-ID map supplies the actual LLVM target. If
/// two descriptors share that target, this bounded analysis supplies no proof;
/// it does not invent another duplicate-body or name-resolution rule.
pub(super) fn selected_source_returns<'ctx>(
    module: &VbcModule,
    selected: impl Fn(u32) -> Maybe<FunctionValue<'ctx>>,
) -> ArrayReturns<'ctx> {
    let mut owners = Map::new();
    for (index, descriptor) in module.functions.iter().enumerate() {
        let Some(target) = selected(descriptor.id.0) else {
            continue;
        };
        owners
            .entry(target)
            .and_modify(|owner| *owner = None)
            .or_insert(Some(index));
    }
    let mut returns = ArrayReturns::default();
    let mut projections = packed_returns::Plan::default();
    let trace_view = std::env::var("VERUM_TRACE_ARRAY_VIEW").ok().filter(|s| !s.is_empty());
    let mut forwarders = fresh_results::Forwarders::default();
    let mut callers = verum_common::List::new();
    for (target, owner) in owners {
        let Some(index) = owner else { continue };
        let descriptor = &module.functions[index];
        if !descriptor.has_source_body || target.count_basic_blocks() != 0
            || target.count_params() as usize != descriptor.params.len()
        {
            continue;
        }
        let Some(body) = descriptor.instructions.as_deref().filter(|body| !body.is_empty()) else {
            continue;
        };
        if body.len() <= 4096
            && body.iter().any(|op| matches!(op, Instruction::MemExtended { sub_op, .. }
                if *sub_op == MemSubOpcode::TypedArrayStore.to_byte()))
            && body.iter().any(|op| matches!(op, Instruction::Ref { .. }))
        {
            callers.push(index);
        }
        if let Some(copy) = byte_copies::selected(module, descriptor, body)
            && !target.get_type().is_var_arg()
        {
            returns.copies.insert(target, copy);
        }
        if !target.get_type().is_var_arg()
            && descriptor.calling_convention == verum_vbc::module::CallingConvention::C
            && descriptor.contexts.is_empty()
            && descriptor.closure_capture_count.is_none()
            && !descriptor.is_generic
            && descriptor.type_params.is_empty()
            && descriptor.invocation_type_params == 0
            && !descriptor.is_generator
            && !descriptor.is_gpu_only
            && descriptor.suspend_point_count == 0
            && !descriptor.requires_intrinsic_implementation()
            && descriptor.has_definition()
            && module
                .get_function(descriptor.id)
                .is_some_and(|d| std::ptr::eq(d, descriptor))
        {
            returns.observe_private(module, target, descriptor, body);
            let shared = sealed_fields::returns_shared_list_view(module, descriptor, body);
            if let Some(filter) = trace_view.as_ref()
                && let Some(name) = module.get_string(descriptor.name)
                && name.contains(filter.as_str())
            {
                eprintln!(
                    "[array-view] {name} id={} shared={shared} params={:?} receiver={:?} result={:?} semantic={:?}",
                    descriptor.id.0, descriptor.params.first().map(|p| &p.type_ref),
                    descriptor.source_receiver, descriptor.return_type, descriptor.semantic_return,
                );
                for (pc, op) in body.iter().take(16).enumerate() {
                    let method = match op {
                        Instruction::CallM { method_id, .. } =>
                            module.get_string(verum_vbc::types::StringId(*method_id)),
                        _ => None,
                    };
                    eprintln!("[array-view] {pc} {op:?} {method:?}");
                }
            }
            if shared {
                returns.shared_list_views.insert(target, descriptor.id);
            }
            if let Some((counts, modes)) =
                byte_borrows::reads(Some(module), body, &descriptor.params)
            {
                let cell1: Map<usize, u64> = counts
                    .into_iter()
                    .filter(|(reg, _)| modes.get(reg) == Some(&ReadStorage::Cell(1)))
                    .map(|(reg, count)| (usize::from(reg.0), count))
                    .collect();
                if !cell1.is_empty() {
                    returns.byte_readers.insert(target, (descriptor.id, cell1));
                }
            } else if let Some(counts) = byte_borrows::slice_readers(
                module,
                body,
                &descriptor.params,
                &descriptor.return_type,
            ) {
                let raw: Map<usize, u64> = counts
                    .into_iter()
                    .map(|(reg, count)| (usize::from(reg.0), count))
                    .collect();
                if !raw.is_empty() {
                    returns.slice_byte_readers.insert(target, (descriptor.id, raw));
                }
            }
        }
        match normalize_byte_array(Some(module), &descriptor.return_type).as_ref() {
            TypeRef::Array { .. } => {
                if let Some(fact) = straight_line_array_return(body) {
                    returns.arrays.insert(target, fact);
                }
                if !target.get_type().is_var_arg()
                    && target.get_type().get_return_type()
                        .is_some_and(|ty| ty.is_int_type() && ty.into_int_type().get_bit_width() == 64)
                    && let Some(proof) = scalar_lists::selected(module, descriptor, body)
                {
                    returns.scalar_lists.insert(target, proof);
                }
                projections.observe(module, descriptor, target, &selected, body, &mut returns);
                forwarders.observe(module, descriptor, target, &selected, body, &mut returns);
            }
            TypeRef::Concrete(verum_vbc::types::TypeId::TEXT)
                if !descriptor.is_generic && descriptor.type_params.is_empty()
                && descriptor.semantic_return.as_ref().is_none_or(|ty| ty == &descriptor.return_type) =>
            {
                returns.text.insert(descriptor.id.0);
            }
            _ => {}
        }
    }
    projections.finish(&mut returns);
    forwarders.finish(&mut returns);
    scalar_lists::plan_list_reads(module, &selected, &callers, &mut returns);
    returns
}

/// A fresh packed allocation can cross an opaque call while no argument,
/// address-taken register or external store can reach it. Track all register
/// aliases of each allocation, so publishing any one retires the entire fact.
#[derive(Default)]
struct PrivatePackedArrays {
    aliases: Map<Reg, (usize, ArrayResultFact)>,
    address_taken: Set<Reg>,
    instruction: usize,
}

impl PrivatePackedArrays {
    fn expose_value(&mut self, register: Reg) {
        if let Some(&(owner, _)) = self.aliases.get(&register) {
            self.aliases.retain(|_, (other, _)| *other != owner);
        }
    }

    fn expose_place(&mut self, register: Reg) {
        self.expose_value(register);
        self.address_taken.insert(register);
    }

    fn assign(&mut self, register: Reg, value: Maybe<(usize, ArrayResultFact)>) {
        self.aliases.remove(&register);
        if let Some(value) = value {
            self.aliases.insert(register, value);
            if self.address_taken.contains(&register) {
                self.expose_value(register);
            }
        }
    }

    fn observe(&mut self, op: &Instruction, facts: &ArrayResultFacts) -> bool {
        use Instruction as I;
        self.instruction += 1;
        match op {
            I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } | I::LoadK { dst, .. }
            | I::LoadUnit { dst } | I::LoadTrue { dst } | I::LoadFalse { dst } => self.assign(*dst, None),
            I::Mov { dst, src } => self.assign(*dst, self.aliases.get(src).copied()),
            I::Ref { dst, src } | I::RefMut { dst, src } | I::RefLocal { dst, src }
            | I::RefObj { dst, src } => {
                self.expose_place(*src);
                self.assign(*dst, None);
            }
            I::Call { dst, args, .. } | I::CallG { dst, args, .. } | I::CallM { dst, args, .. } => {
                if usize::from(args.count) > 64
                    || args.start.0.checked_add(u16::from(args.count.saturating_sub(1))).is_none()
                {
                    return false;
                }
                if let I::CallM { receiver, .. } = op {
                    self.expose_place(*receiver);
                }
                for argument in args.iter() {
                    self.expose_place(argument);
                }
                self.assign(*dst, None);
            }
            I::DropTyped { src, type_ref } if verum_vbc::drop_plan::has_trivial_cleanup(type_ref) => {
                self.assign(*src, None);
            }
            I::BinaryI { dst, a, b, .. } | I::CmpI { dst, a, b, .. } | I::CmpU { dst, a, b, .. } => {
                self.expose_value(*a);
                self.expose_value(*b);
                self.assign(*dst, None);
            }
            I::Assert { .. } | I::Nop => {}
            I::InitMemory { dst, .. } => {
                let private = facts.get(*dst).and_then(|fact| {
                    matches!(fact, ArrayResultFact::Packed { .. }).then_some((self.instruction, fact))
                });
                self.assign(*dst, private);
            }
            I::MemExtended { sub_op, operands } if *sub_op == MemSubOpcode::X25519ScalarMult.to_byte() => {
                let Ok((dst, _)) = verum_vbc::encoding::decode_x25519_operands(operands, &mut 0) else { return false };
                self.assign(dst, facts.get(dst).map(|fact| (self.instruction, fact)));
            }
            I::MemExtended { sub_op, operands } => {
                let Some(layout) = verum_vbc::encoding::PackedArrayLayout::for_subopcode(*sub_op) else {
                    return false;
                };
                let Ok(array) = layout.decode(operands, &mut 0) else { return false };
                let [first, second, last] = array.regs;
                match MemSubOpcode::from_byte(*sub_op) {
                    Some(MemSubOpcode::NewByteArray | MemSubOpcode::NewTypedArray) => {
                        self.expose_value(second);
                        self.expose_value(last);
                        let private = facts.get(first).and_then(|fact| {
                            matches!(fact, ArrayResultFact::Packed { .. }).then_some((self.instruction, fact))
                        });
                        self.assign(first, private);
                    }
                    Some(MemSubOpcode::ByteArrayStore | MemSubOpcode::TypedArrayStore) => {
                        self.expose_value(second);
                        self.expose_value(last);
                    }
                    Some(MemSubOpcode::ByteArrayLoad | MemSubOpcode::TypedArrayLoad) => {
                        self.expose_value(last);
                        self.assign(first, None);
                    }
                    _ => return false,
                }
            }
            // An unsupported operation may publish a value or the address of a
            // frame register. A later allocation cannot erase that exposure.
            _ => return false,
        }
        self.aliases.len() <= 64 && self.address_taken.len() <= 64
    }
}

/// Identity of the literal producer, revalidated against the final native
/// edge whenever its returned allocation supplies a borrowed argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ByteInitializer {
    pub(super) instruction: usize,
    pub(super) target: verum_vbc::module::FunctionId,
    pub(super) destination: Reg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReadStorage {
    /// A sealed packed slice with a statically known stride.
    Cell(u8),
    /// A selected, fresh List of byte values stored in native word slots.
    ListWords,
    /// A fully initialized word list. Never a packed array or a byte-copy source.
    Repeated(verum_vbc::TypeId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ViewStorage {
    Cell(u8),
    /// A direct object word, never a pointer to a local spill.
    List { arguments: u8 },
    /// Each word was initialized before borrowing the entire local list.
    Repeated { element: verum_vbc::TypeId, allocation: Reg },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ByteReaderKind {
    /// Verified read-only `GetE` parameter (`byte_reads` with `ReadStorage::Cell(1)`).
    Cell,
    /// Verified read-only `RefSlice` (`stride == 0, Shared`) parameter (`slice_readers`).
    Slice,
    /// Whole-object loan to a selected, read-only fixed-array argument.
    Repeated(verum_vbc::TypeId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ByteView {
    pub(super) storage: ViewStorage,
    pub(super) count: u64,
    pub(super) initializer: Maybe<ByteInitializer>,
}

#[derive(Default)]
pub(super) struct ArrayStorage {
    pub(super) field_transfers: Map<usize, super::vbc_lowering::instruction_flow::field_transfer::Transfer>,
    pub(super) emitted_transfers: Set<usize>,
    pub(super) sealed_field_reads: Map<usize, u64>,
    // A checked opaque owner at exactly this use, never an integer dtype fact.
    pub(super) borrowed_tensor_reads: Map<usize, Reg>,
    pub(super) list_reader: Maybe<super::vbc_lowering::instruction_flow::list_loans::Reader>,
    // Facts describe VBC instruction inputs. Native helper set_register calls
    // do not advance them; finish_instruction performs one atomic transfer.
    facts: ArrayResultFacts,
    pub(super) byte_reads: Map<Reg, u64>,
    pub(super) slice_reads: Map<Reg, u64>,
    pub(super) used_slice_reads: Set<Reg>,
    pub(super) read_storage: Map<Reg, ReadStorage>,
    pub(super) list_borrows: Map<usize, (Reg, ByteView)>,
    pub(super) byte_copy: Maybe<byte_copies::ByteCopy>,
    pub(super) has_copy_returns: bool,
    /// Index register and initialized extent at each guarded table or List access.
    pub(super) table_bounds: Map<usize, (Reg, u64)>,
    pub(super) copy_slots: Set<(usize, Reg)>,
    pub(super) copy_reads: Set<super::vbc_lowering::instruction_flow::copied_arrays::Read>,
    pub(super) byte_views: Map<Reg, ByteView>,
    /// A sealed no-argument array result during the setup of its bounds.
    pub(super) returned_bytes: Maybe<ByteInitializer>,
    pub(super) has_byte_lists: bool,
    pub(super) has_projection_slots: bool,
    pub(super) list_slots: Map<(usize, usize), Reg>,
    pub(super) list_uses: Set<super::vbc_lowering::instruction_flow::byte_lists::Obligation>,
    private_packed: Maybe<PrivatePackedArrays>,
    array_values: Set<Reg>,
    projection: Maybe<(Reg, Maybe<ArrayResultFact>)>,
    pending_result: Maybe<(Reg, ArrayResultFact)>,
    moved_array: Maybe<Reg>,
    has_generic_access: bool,
    first_packed: Maybe<usize>,
    // A private allocation may coexist with unrelated generic operands.
    // No call result or fixed-array parameter inherits this permission.
    private_typed: Set<Reg>,
    // A single selected local output. Its proof never licenses a generic
    // container operation, field copy or separate array-valued call.
    private_byte_output: Maybe<Reg>,
    pub(super) projection_calls: Map<usize, (Reg, verum_vbc::module::FunctionId)>,
    /// Verified read-only byte-reader call edges (`call_pc -> (arg_index, callee_id, count, kind)`)
    /// whose preceding `Ref` in `list_borrows` was treated as non-escaping for its packed producer.
    pub(super) verified_reader_calls:
        Map<usize, (usize, verum_vbc::module::FunctionId, u64, ByteReaderKind)>,
    // A read-only call can coexist with unrelated generic operations. The
    // corresponding native edge in projection_calls must still be discharged.
    closed_reads: Map<usize, packed_returns::ProjectedReturn>,
    method_reads: Maybe<Box<packed_returns::MethodReads>>,
    scalar_calls: Map<usize, scalar_lists::ScalarList>,
    /// Direct producers whose unadapted native return must supply a List.
    selected_read_calls: Set<usize>,
    pub(super) read_calls: Map<usize, super::native_call::private_reads::ReadCall>,
    pub(super) repeated_reads: Map<usize,(Reg, private_reads::Repeat)>,
    pub(super) received_repeats: Set<usize>,
    selected_indices: Map<usize, private_reads::Index>,
    selected_identities: Set<usize>,
    selected_private_lists: Set<usize>,
    /// Earlier and loop-carried direct calls that must not take a scratch slot's address.
    selected_word_calls: Set<usize>,
    straight_line: bool,
}

/// The normal edge of a generated drop-and-rethrow scope is still linear.
/// Validate the nesting, the skip jump and the entire exceptional arm before
/// retaining any selected fact at the beginning of a protected block.
fn linear_array_path(body: &[Instruction], parameter_count: usize) -> bool {
    use Instruction as I;
    let mut probe = ArrayResultFacts::default();
    // Passing the same register through a protected scope does not
    // establish a parameter ABI. Keep the independent slice admission
    // check, including its exceptional handler operands.
    let observes_parameter = parameter_count != 0
        && body
            .iter()
            .filter_map(generic_container)
            .any(|reg| usize::from(reg.0) < parameter_count);
    let mut handlers = verum_common::List::new();
    let mut cleanups = None;
    let mut resume = 0;
    for (pc, op) in body.iter().enumerate() {
        if pc < resume {
            continue;
        }
        match op {
            I::TryBegin { handler_offset } => {
                if observes_parameter || body.len() > 4096 || handlers.len() >= 64 {
                    return false;
                }
                let Some(entry) = pc.checked_add_signed(*handler_offset as isize) else {
                    return false;
                };
                if entry <= pc || handlers.last().is_some_and(|outer| entry >= *outer) {
                    return false;
                }
                handlers.push(entry);
            }
            I::TryEnd => {
                let Some(entry) = handlers.pop() else {
                    return false;
                };
                let Some(I::Jmp { offset }) = body.get(pc + 1) else {
                    return false;
                };
                let ranges = cleanups.get_or_insert_with(|| {
                    super::vbc_lowering::instruction_flow::unwind_cleanup_ranges(body)
                });
                let Some(&rethrow) = ranges.get(&entry) else {
                    return false;
                };
                resume = rethrow + 1;
                if entry != pc + 2
                    || resume >= body.len()
                    || (pc + 1).checked_add_signed(*offset as isize) != Some(resume)
                {
                    return false;
                }
            }
            // Calls and drops still discard storage at instruction transfer.
            I::Call { .. }
            | I::CallG { .. }
            | I::CallM { .. }
            | I::DropRef { .. }
            | I::DropTyped { .. } => {}
            I::Ret { .. } | I::RetV if handlers.is_empty() => {}
            _ if probe.observe(op) => {}
            _ => return false,
        }
    }
    handlers.is_empty()
}

impl ArrayStorage {
    #[cfg(test)]
    pub(super) fn for_body(body: &[Instruction], parameters: &[verum_vbc::module::ParamDescriptor]) -> Self {
        Self::for_body_in(None, body, parameters)
    }

    pub(super) fn for_body_in(
        module: Option<&VbcModule>,
        body: &[Instruction],
        parameters: &[verum_vbc::module::ParamDescriptor],
    ) -> Self {
        let straight_line = linear_array_path(body, parameters.len());
        let first_packed = body.iter().position(|op| Self::packed_producer(op).is_some());
        let (byte_reads, read_storage) =
            byte_borrows::reads(module, body, parameters).unwrap_or_default();
        Self {
            first_packed,
            has_byte_lists: body.iter().any(|op| matches!(op, Instruction::MemExtended { sub_op, .. }
                if *sub_op == MemSubOpcode::NewByteList.to_byte())),
            private_packed: (body.len() <= 1024 && first_packed.is_some()
                && super::vbc_lowering::has_linear_fallthrough(body))
                .then(PrivatePackedArrays::default),
            has_generic_access: body
                .iter()
                .any(|i| generic_container(i).is_some_and(|r| !byte_reads.contains_key(&r)))
                && !only_stable_slice_operands(body, parameters),
            byte_reads,
            read_storage,
            straight_line,
            ..Self::default()
        }
    }

    pub(super) fn classify_inputs(
        &mut self,
        flow: &super::vbc_lowering::instruction_flow::InstructionFlow,
        body: &[Instruction],
        parameters: &[verum_vbc::module::ParamDescriptor],
        inputs: &mut ContainerInputs,
        module: Maybe<&VbcModule>,
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
    ) -> Result<SelectionStatus> {
        let mut selection = SelectionStatus::Other;
        if self.has_generic_access && !self.straight_line {
            let constants = module.map_or(&[][..], |module| module.constants.as_slice());
            let tables = flow.private_typed_tables(body, parameters.len(), inputs, constants)?;
            self.private_typed = tables.allocations;
            self.table_bounds = tables.bounds;
        }
        if self.has_generic_access && !self.straight_line
            && let Some(proven) = flow.private_table_reads(body, parameters, &selected)?
        {
            inputs.extend(proven);
            self.has_generic_access = false;
        } else if self.has_generic_access && !self.straight_line
            && let Some(proven) = selection.check(flow.selected_container_inputs(body, &selected)?)?
        {
            inputs.extend(proven);
            self.has_generic_access = false;
        } else if self.has_generic_access && !self.straight_line
            && self.has_copy_returns
            && let Some(proven) = flow.copied_byte_inputs(body, module, &selected)?
        {
            inputs.extend(proven.inputs);
            self.copy_reads = proven.reads;
            self.copy_slots = proven.call_slots;
            self.has_generic_access = false;
        } else if self.has_generic_access && !self.straight_line
            && let Some((proven, required)) = flow.byte_list_inputs(body)?
        {
            inputs.extend(proven);
            self.list_uses = required;
            self.has_generic_access = false;
        } else if self.has_generic_access && !self.straight_line
            && (self.first_packed.is_some() || parameters.iter().any(|p| {
                let mut ty = &p.type_ref;
                while let TypeRef::Reference { inner, .. } = ty { ty = inner; }
                matches!(ty, TypeRef::Array { .. })
            }))
        {
            // Keep the barrier until discharge_proved_generic_accesses
            // checks every reachable operand. A checked local access does
            // not authorize even one access through an incoming reference.
            flow.local_list_inputs(body, module, inputs, &mut self.table_bounds, &mut self.copy_slots)?;
        }
        Ok(selection)
    }

    pub(super) fn list_argument(&self, pc: usize, index: usize, register: Reg) -> Reg {
        use super::vbc_lowering::instruction_flow::byte_lists::Obligation;
        if self.list_uses.is_empty() { return register; }
        self.list_uses.iter().find_map(|item| match *item {
            Obligation::Forward { pc: site, source, index: argument, carrier }
                if site == pc && argument == index && source == register => Some(carrier),
            _ => None,
        }).unwrap_or(register)
    }

    /// Only the selected, receiver-bearing source path uses this object
    /// argument. An intercepted runtime append has its own receiver handling.
    pub(super) fn list_receiver(&self, pc: usize, register: Reg) -> Reg {
        use super::vbc_lowering::instruction_flow::byte_lists::Obligation;
        self.list_uses.iter().find_map(|item| match *item {
            Obligation::Receiver { pc: site, source, carrier, .. }
                if site == pc && source == register => Some(carrier),
            _ => None,
        }).unwrap_or(register)
    }

    pub(super) fn require_list_reader(
        &mut self,
        reader: super::vbc_lowering::instruction_flow::list_loans::Reader,
        inputs: &mut ContainerInputs,
    ) {
        if !self.has_generic_access
            || reader.inputs.keys().any(|pc| inputs.contains_key(pc))
            || reader.producers.keys().any(|pc| self.scalar_calls.contains_key(pc))
        {
            return;
        }
        // Every generic operand is now covered by a must-live List
        // obligation or by the unchanged slice ABI. The seal is mandatory.
        for (&site, &(_, proof)) in &reader.producers {
            self.scalar_calls.insert(site, proof);
        }
        inputs.extend(reader.inputs.iter().map(|(&pc, &source)| (pc, source)));
        self.list_reader = Some(reader);
        self.has_generic_access = false;
    }

    pub(super) fn accepts_selected_reads(&self) -> bool {
        self.has_generic_access && !self.straight_line
    }

    /// Fill individual gaps only after the other passes have chosen their
    /// projections. No declaration, local guess, or competing representation
    /// can be overwritten. Full coverage still belongs to the discharge pass.
    pub(super) fn add_selected_list_reads(
        &mut self,
        flow: &super::vbc_lowering::instruction_flow::InstructionFlow,
        body: &[Instruction],
        parameters: usize,
        inputs: &mut ContainerInputs,
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
    ) -> Result<()> {
        if !self.has_generic_access || self.straight_line {
            return Ok(());
        }
        let plan = flow.selected_list_read_sites(body, selected)?;
        self.install_selected_reads(parameters, inputs, plan)
    }

    pub(super) fn install_selected_reads(
        &mut self,
        parameters: usize,
        inputs: &mut ContainerInputs,
        plan: super::vbc_lowering::instruction_flow::selected_reads::ReadSites,
    ) -> Result<()> {
        for (pc, (arr, site)) in plan.reads {
            if usize::from(arr.0) < parameters {
                continue;
            }
            let read = (arr, Some(ArrayResultFact::List));
            if inputs.get(&pc).is_some_and(|prior| *prior != read)
                || self.read_storage.contains_key(&arr)
                || self.slice_reads.contains_key(&arr)
                || self.table_bounds.contains_key(&pc)
                || self.sealed_field_reads.contains_key(&pc)
                || self.borrowed_tensor_reads.contains_key(&pc)
                || self.method_reads.as_ref().is_some_and(|plan| plan.origins.contains_key(&pc))
            {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    format!("conflicting layout at selected List read {pc} in r{}", arr.0).into(),
                ));
            }
            if !inputs.contains_key(&pc) {
                self.selected_read_calls.insert(site);
                let repeated = plan.repeated.get(&site).copied();
                if let Some(witness) = repeated {
                    self.repeated_reads.insert(site,witness);
                    self.copy_slots.extend(plan.checked_slots.iter().copied());
                    self.selected_identities.extend(plan.identities.iter().copied());
                    self.selected_word_calls.extend(plan.identities.iter().copied());
                }
                if let Some(&index) = plan.indices.get(&pc) {
                    if !plan.identities.contains(&index.identity)
                        || self.selected_indices.insert(index.method, index).is_some_and(|prior| prior != index)
                    {
                        return Err(LlvmLoweringError::UnprovenArrayStorage(
                            format!("conflicting integer producer for List read at ordinal {pc}").into(),
                        ));
                    }
                    if repeated.is_none() {
                        self.selected_private_lists.insert(site);
                        self.selected_identities.extend(plan.identities.iter().copied());
                        self.selected_word_calls.extend(plan.identities.iter().copied());
                    }
                }
                if let Some(calls) = plan.requires.get(&pc) {
                    self.selected_word_calls.extend(calls.iter().copied());
                }
                inputs.insert(pc, read);
            }
        }
        Ok(())
    }

    /// Clear the mixed-storage barrier once every reachable generic container
    /// operand is independently proved (exact `inputs` fact, `byte_reads`,
    /// `sealed_field_reads`, `method_reads`, or a never-overwritten,
    /// never-address-taken slice parameter). Fails closed on any unproven
    /// operand or any instruction that could rebind or take the place of a
    /// required slice parameter.
    pub(super) fn discharge_proved_generic_accesses(
        &mut self,
        flow: &super::vbc_lowering::instruction_flow::InstructionFlow,
        body: &[Instruction],
        parameters: &[verum_vbc::module::ParamDescriptor],
        inputs: &ContainerInputs,
    ) -> AccessReport {
        let mut report = AccessReport::default();
        if !self.has_generic_access || self.straight_line {
            return report;
        }
        let is_immutable_slice = |reg: Reg| {
            let Some(param) = parameters.get(usize::from(reg.0)) else {
                return false;
            };
            matches!(&param.type_ref, TypeRef::Slice(_))
                || matches!(
                    &param.type_ref,
                    TypeRef::Reference {
                        mutability: verum_vbc::types::Mutability::Immutable,
                        inner,
                        ..
                    } if matches!(inner.as_ref(), TypeRef::Slice(_))
                )
        };
        let is_mutable_slice = |reg: Reg| {
            let Some(param) = parameters.get(usize::from(reg.0)) else {
                return false;
            };
            matches!(
                &param.type_ref,
                TypeRef::Reference {
                    mutability: verum_vbc::types::Mutability::Mutable,
                    inner,
                    ..
                } if matches!(inner.as_ref(), TypeRef::Slice(_))
            )
        };
        let mut needed_immutable_slices = Set::new();
        let mut needed_mutable_slices = Set::new();
        let mut moved_reads = Set::new();
        for (pc, op) in body.iter().enumerate() {
            if !flow.reachable.get(pc).copied().unwrap_or(false) {
                continue;
            }
            let Some(reg) = generic_container(op) else {
                continue;
            };
            let proved_by_input = inputs
                .get(&pc)
                .is_some_and(|(r, fact)| *r == reg && fact.is_some());
            let proved_by_byte_read = self.byte_reads.contains_key(&reg);
            let proved_by_sealed_field = self.sealed_field_reads.contains_key(&pc);
            let proved_by_method_read = self
                .method_reads
                .as_ref()
                .is_some_and(|plan| plan.origins.get(&pc).is_some_and(|(r, _)| *r == reg));
            if proved_by_input
                || proved_by_byte_read
                || proved_by_sealed_field
                || proved_by_method_read
            {
                continue;
            }
            if is_immutable_slice(reg) {
                needed_immutable_slices.insert(reg);
            } else if is_mutable_slice(reg) {
                needed_mutable_slices.insert(reg);
            } else if body.len() <= 4096 && matches!(op, Instruction::GetE { .. }) {
                report.deferred.get_or_insert(pc);
                moved_reads.insert(pc);
            } else {
                report.blocked = Some(pc);
                return report;
            }
            if needed_immutable_slices.len() + needed_mutable_slices.len() > 64 {
                return AccessReport::default();
            }
        }
        if !moved_reads.is_empty()
            && !matches!(
                flow.independent_slice_moves(body, &moved_reads, parameters.len(), is_immutable_slice),
                Ok(true)
            )
        {
            return report;
        }
        report.deferred = None;
        if !needed_mutable_slices.is_empty()
            && !body.iter().all(|op| match op {
                Instruction::TryBegin { .. }
                | Instruction::TryEnd
                | Instruction::RethrowException => true,
                _ => operands::Operands::decode(op)
                    .is_some_and(|roles| roles.preserves_slice_parameters(&needed_mutable_slices)),
            })
        {
            return report;
        }
        if !needed_immutable_slices.is_empty() {
            let stable = body.iter().all(|op| match op {
                Instruction::TryBegin { .. }
                | Instruction::TryEnd
                | Instruction::RethrowException => true,
                _ => {
                    let Some(roles) = operands::Operands::decode(op) else {
                        return false;
                    };
                    let writes_input = match roles.assignment {
                        operands::Assignment::None => false,
                        operands::Assignment::Overwrite(dst)
                        | operands::Assignment::Allocate(dst) => {
                            needed_immutable_slices.contains(&dst)
                        }
                        operands::Assignment::OverwriteRange(range) => range
                            .iter()
                            .any(|dst| needed_immutable_slices.contains(&dst)),
                        operands::Assignment::OverwritePair(a, b) => {
                            needed_immutable_slices.contains(&a)
                                || needed_immutable_slices.contains(&b)
                        }
                        // Reading an immutable slice parameter by value (`Mov { dst, src }`)
                        // never modifies `src`; any unproved use of `dst` fails above.
                        operands::Assignment::Move(dst, _) => {
                            needed_immutable_slices.contains(&dst)
                        }
                    };
                    if writes_input
                        || roles
                            .projection
                            .is_some_and(|r| needed_immutable_slices.contains(&r))
                        || roles
                            .packed_base
                            .is_some_and(|r| needed_immutable_slices.contains(&r))
                    {
                        return false;
                    }
                    let allows_value_read = matches!(
                        op,
                        Instruction::Call { .. }
                            | Instruction::CallG { .. }
                            | Instruction::CallM { .. }
                            | Instruction::Spawn { .. }
                    ) || matches!(
                        op,
                        Instruction::DropTyped { type_ref, .. }
                            if verum_vbc::drop_plan::has_trivial_cleanup(type_ref)
                    );
                    if !allows_value_read
                        && roles
                            .escapes
                            .iter()
                            .any(|r| needed_immutable_slices.contains(r))
                    {
                        return false;
                    }
                    true
                }
            });
            if !stable {
                return report;
            }
        }
        self.has_generic_access = false;
        report
    }

    #[cfg(test)]
    pub(super) fn check_parameters(
        &self,
        parameters: &[verum_vbc::module::ParamDescriptor],
    ) -> Result<()> {
        self.check_parameters_in(None, parameters, verum_common::Text::new)
    }

    pub(super) fn check_parameters_in(
        &self,
        module: Option<&VbcModule>,
        parameters: &[verum_vbc::module::ParamDescriptor],
        detail: impl FnOnce() -> verum_common::Text,
    ) -> Result<()> {
        if !self.has_generic_access {
            return Ok(());
        }
        for (index, parameter) in parameters.iter().enumerate() {
            if self.byte_reads.contains_key(&Reg(index as u16)) {
                continue;
            }
            let mut ty = &parameter.type_ref;
            while let TypeRef::Reference { inner, .. } = ty {
                ty = inner;
            }
            if let TypeRef::Array { element, length } = normalize_byte_array(module, ty).as_ref() {
                let element = match element.as_ref() {
                    TypeRef::Concrete(id) => format!(", element type #{}", id.0),
                    _ => Default::default(),
                };
                return Err(LlvmLoweringError::UnprovenArrayStorage(format!(
                    "fixed-array parameter needs a selected argument storage contract (r{index}{element}, length {length}){}",
                    detail()
                ).into()));
            }
        }
        Ok(())
    }

    pub(super) fn get(&self, register: Reg) -> Maybe<ArrayResultFact> {
        if let Some((source, fact)) = self.projection
            && source == register {
            return fact;
        }
        self.facts.get(register).or_else(|| {
            self.private_packed.as_ref()?.aliases.get(&register).map(|&(_, fact)| fact)
        })
    }

    pub(super) fn is_array(&self, register: Reg) -> bool {
        self.array_values.contains(&register) || self.projection.is_some_and(|(source, _)| source == register)
    }

    pub(super) fn set_projection(&mut self, input: Maybe<(Reg, Maybe<ArrayResultFact>)>) {
        self.projection = input;
    }

    pub(super) fn forget_value(&mut self, register: Reg) {
        self.array_values.remove(&register);
    }

    pub(super) fn mark_array(&mut self, register: Reg) {
        self.array_values.insert(register);
    }

    pub(in crate::llvm) fn record_sealed_packed(&mut self, register: Reg, count: u64) {
        self.pending_result = Some((
            register,
            ArrayResultFact::Packed {
                width: 1,
                float: false,
                count,
            },
        ));
    }

    pub(super) fn begin_instruction(&mut self, instruction: &Instruction) {
        self.advance_views(instruction);
        self.pending_result = None;
        if let Instruction::CloneTyped { src, type_ref: TypeRef::Array { .. }, .. } = instruction
            && let Some((input, Some(fact @ (ArrayResultFact::List | ArrayResultFact::Packed { .. })))) = self.projection
            && input == *src
        {
            // This input is conditional on the verified incoming field stores.
            // Transfer it with the same checked copy rule as a local producer.
            self.facts.record_selected_result(input, fact);
        }
        self.moved_array = match instruction {
            Instruction::Mov { dst, src }
            | Instruction::CloneTyped { dst, src, type_ref: TypeRef::Array { .. } }
                if self.is_array(*src) => Some(*dst),
            _ => None,
        };
    }

    pub(super) fn call_result(
        &mut self,
        destination: Reg,
        fact: Maybe<ArrayResultFact>,
    ) -> Result<()> {
        // Any generic access still lacking a proof must remain conservative.
        // Refuse the entire callable instead of letting a later branch's List
        // mark authorize an earlier packed/unknown value's container probe.
        if fact != Some(ArrayResultFact::List) && self.has_generic_access && !self.straight_line {
            return Err(LlvmLoweringError::UnprovenArrayStorage(
                "array call result crosses unsupported native control flow".into(),
            ));
        }
        self.mark_array(destination);
        self.pending_result = fact.map(|fact| (destination, fact));
        Ok(())
    }

    pub(super) fn finish_instruction(&mut self, instruction: &Instruction) -> Result<()> {
        self.finish_views(instruction);
        self.facts.observe(instruction);
        self.finish_copy(instruction);
        if self.private_packed.as_mut().is_some_and(|private| !private.observe(instruction, &self.facts)) {
            self.private_packed = None;
        }
        if let Some((destination, fact)) = self.pending_result.take() {
            self.facts.record_selected_result(destination, fact);
        }
        if let Some(destination) = self.moved_array.take() {
            self.mark_array(destination);
        }
        if let Some(destination) = self.packed_destination(instruction)? {
            self.mark_array(destination);
        }
        Ok(())
    }

    fn packed_producer(instruction: &Instruction) -> Maybe<(MemSubOpcode, &[u8])> {
        let Instruction::MemExtended { sub_op, operands } = instruction else {
            return None;
        };
        match MemSubOpcode::from_byte(*sub_op)? {
            kind @ (MemSubOpcode::NewByteArray | MemSubOpcode::NewTypedArray
                | MemSubOpcode::X25519ScalarMult) => Some((kind, operands)),
            _ => None,
        }
    }

    fn packed_destination(&self, instruction: &Instruction) -> Result<Maybe<Reg>> {
        if let Instruction::InitMemory {
            dst,
            type_ref: TypeRef::Array { element, .. },
            ..
        } = instruction
            && let Some(packed) = verum_vbc::array_storage::PackedElement::for_element(element)
        {
            if self.has_generic_access && !self.straight_line
                && !(packed.width > 1 && self.private_typed.contains(dst))
                && !(packed.width == 1
                    && (self.private_byte_output == Some(*dst) || self.private_typed.contains(dst)))
            {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    format!("InitMemory produces r{} with no proof of separate storage for packed arrays and generic container accesses across control flow", dst.0).into(),
                ));
            }
            return Ok(Some(*dst));
        }
        let Some((kind, operands)) = Self::packed_producer(instruction) else {
            return Ok(None);
        };
        let destination = verum_vbc::encoding::decode_reg(operands, &mut 0).map_err(|_| {
            LlvmLoweringError::UnprovenArrayStorage(
                format!("{kind:?} has an invalid destination register").into(),
            )
        })?;
        if self.has_generic_access && !self.straight_line
            && !(kind == MemSubOpcode::NewTypedArray && self.private_typed.contains(&destination))
            && !(kind == MemSubOpcode::NewByteArray
                && (self.private_byte_output == Some(destination)
                    || self.private_typed.contains(&destination)))
        {
            return Err(LlvmLoweringError::UnprovenArrayStorage(
                format!("{kind:?} produces r{} with no proof of separate storage for packed arrays and generic container accesses across control flow", destination.0).into(),
            ));
        }
        Ok(Some(destination))
    }

    /// All static storage facts are fixed after input classification. Reject
    /// an unproved allocation before emitting any instruction from this body.
    /// Skip the scan entirely for functions without a potential conflict.
    pub(super) fn preflight_allocations(
        &self,
        flow: &super::vbc_lowering::instruction_flow::InstructionFlow,
        body: &[Instruction],
    ) -> std::result::Result<(), (usize, LlvmLoweringError)> {
        if self.has_generic_access && !self.straight_line
            && let Some(start) = self.first_packed
        {
            for (pc, op) in body.iter().enumerate().skip(start) {
                if flow.reachable[pc] {
                    self.packed_destination(op).map_err(|err| (pc, err))?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn enter_block(&mut self, previous: &Instruction) {
        self.byte_views.clear();
        self.returned_bytes = None;
        // Only the normal successor of a validated TryBegin has exactly
        // this predecessor. No facts are carried into its cleanup handler.
        if !self.straight_line || !matches!(previous, Instruction::TryBegin { .. }) {
            self.facts.clear();
        }
        self.private_packed = None;
    }
}

#[cfg(test)]
#[path = "../../tests/unit/array_storage.rs"]
mod tests;

#[cfg(test)]
#[path = "../../tests/unit/array_list_copies.rs"]
mod list_copy_tests;
