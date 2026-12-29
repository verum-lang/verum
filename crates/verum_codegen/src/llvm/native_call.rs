//! Actual emitted-call evidence for later reference representation analysis.
//!
//! These records confer no owning lifetime or declared reference capability.
//! A source body is usable only while its emitted implementation still exists
//! unchanged; runtime replacement and missing evidence remain opaque.
use verum_common::{List, Map, Text};
use verum_llvm::{
    attributes::AttributeLoc,
    module::Module,
    values::{
        AnyValue, AsValueRef, BasicMetadataValueEnum, BasicValue, BasicValueEnum, CallSiteValue,
        FunctionValue, InstructionOpcode,
    },
};

mod byte_arguments;
mod field_arguments;
mod byte_copies;
mod list_arguments;
pub(super) mod private_reads;
#[cfg(any(test, feature = "iteration-step-diagnostics"))]
#[path = "iteration_step.rs"]
pub(super) mod iteration_step;

// A restriction, never evidence of a valid call. Attach this before capturing
// the source body so its original seal covers the complete entry contract.
const CLOSED_CALLERS: &str = "verum.closed-callers";

pub(super) fn requires_closed_callers(function: FunctionValue<'_>) -> bool {
    function
        .get_string_attribute(AttributeLoc::Function, CLOSED_CALLERS)
        .is_some()
}

fn restrict_to_closed_callers(function: FunctionValue<'_>) {
    let context = function.get_type().get_context();
    let marker = context.create_string_attribute(CLOSED_CALLERS, "");
    function.add_attribute(AttributeLoc::Function, marker);
}

#[cfg(test)]
#[path = "../../tests/llvm/native_body_seal.rs"]
mod native_body_seal_tests;

/// Physical adaptation performed by call lowering, before the native call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ArgumentView {
    Register(u16),
    /// Runtime sidecar selects the original cell when present, otherwise the
    /// register word. This is not unconditional evidence of an address.
    FieldCellOrRegister(u16),
    TemporaryCell(u16),
    Adjusted(u16),
}

impl ArgumentView {
    /// A declaration may request a field sidecar even when none exists.
    /// Preserve the spill receipt only if the selected operand is unchanged.
    pub(super) fn after_field_selection(self, before: BasicValueEnum<'_>, after: BasicValueEnum<'_>) -> Self {
        match self {
            Self::Register(reg) => Self::FieldCellOrRegister(reg),
            Self::TemporaryCell(_) if before.as_value_ref() == after.as_value_ref() => self,
            _ => self.opaque(),
        }
    }

    /// An integral pointer and a register word carry the same address only
    /// across a direct cast at the selected target's full pointer width.
    pub(crate) fn after_coercion(
        self,
        before: BasicMetadataValueEnum<'_>,
        after: BasicMetadataValueEnum<'_>,
        target: Option<&verum_llvm::targets::TargetMachine>,
    ) -> Self {
        if before.as_value_ref() == after.as_value_ref() {
            return self;
        }
        if matches!(self, Self::Register(_)) && preserves_address_word(before, after, target) {
            return self;
        }
        self.opaque()
    }

    fn opaque(self) -> Self {
        let reg = match self {
            Self::Register(reg)
            | Self::FieldCellOrRegister(reg)
            | Self::TemporaryCell(reg)
            | Self::Adjusted(reg) => reg,
        };
        Self::Adjusted(reg)
    }
}

pub(super) fn preserves_address_word(
    before: BasicMetadataValueEnum<'_>,
    after: BasicMetadataValueEnum<'_>,
    target: Option<&verum_llvm::targets::TargetMachine>,
) -> bool {
    let (Ok(before), Ok(after)) = (BasicValueEnum::try_from(before), BasicValueEnum::try_from(after)) else {
        return false;
    };
    let Some(cast) = after.as_instruction_value() else { return false; };
    let (word, address) = match (cast.get_opcode(), before, after) {
        (InstructionOpcode::IntToPtr, BasicValueEnum::IntValue(word), BasicValueEnum::PointerValue(address))
        | (InstructionOpcode::PtrToInt, BasicValueEnum::PointerValue(address), BasicValueEnum::IntValue(word)) => (word, address),
        _ => return false,
    };
    word.get_type().get_bit_width() == 64
        && address.get_type().get_address_space() == verum_llvm::AddressSpace::default()
        && cast.get_operand(0).and_then(|operand| operand.value())
            .is_some_and(|input| input.as_value_ref() == before.as_value_ref())
        && target.is_some_and(|machine| machine.get_target_data().get_pointer_byte_size(None) == 8)
}

#[derive(Debug, Clone)]
pub(crate) struct NativeArgument<'ctx> {
    pub view: ArgumentView,
    pub value: BasicMetadataValueEnum<'ctx>,
}

impl NativeArgument<'_> {
    pub(super) fn carrier_register(&self) -> Option<verum_vbc::Reg> {
        let ArgumentView::Register(register) = self.view else { return None; };
        let word = BasicValueEnum::try_from(self.value).ok()?;
        (word.is_pointer_value() || word.is_int_value() && word.into_int_value().get_type().get_bit_width() == 64)
            .then_some(verum_vbc::Reg(register))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ResultView {
    Word,
    /// The existing caller normalization emitted a load through the raw result.
    LoadedSlot,
    /// A bridge changed the shape; no source-return substitution is allowed.
    Opaque,
}

#[derive(Debug, Clone)]
pub(crate) struct NativeCallReceipt<'ctx> {
    pub instruction: usize,
    pub destination: u16,
    pub call: CallSiteValue<'ctx>,
    pub arguments: List<NativeArgument<'ctx>>,
    pub result: Option<BasicValueEnum<'ctx>>,
    pub result_view: ResultView,
}

/// Actual non-call producer/adaptation or a deferred object-consuming view.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ReferenceSiteKind {
    /// A selected direct argument still carries the emitted shared byte cell.
    WholeByteView { register: verum_vbc::Reg, view: super::array_storage::ByteView },
    /// Emitted only after allocating and copying the actual packed bytes.
    OwnedByteCopy(super::array_storage::byte_copies::ByteCopy),
    ListSlotAppend(u16, bool),
    /// Actual register cell before direct or method call adaptation.
    CallInputSlot(u16),
    /// A physical call to declaration-selected Drop glue with the checked
    /// byte List object. This consumes the owner, never a borrowed slot.
    OwnedByteListDrop { owner: verum_vbc::TypeId, target: verum_vbc::FunctionId },
    /// Entry alloca holding the current original field address for this register.
    FieldAddressSlot(u16),
    ValueInput(u16),
    /// SPEC selected a headerless, word-strided record for this exact operand.
    InlineRecordOutput { register: u16, declaration: u32, fields: u32 },
    /// The anchored byte GEP was emitted using the ordinary object header.
    BoxedWordField { base: u16, field: u32 },
    /// Every implementation arm in a source-witnessed object switch emits a native call.
    ObjectMethodArms { receiver: u16, count: usize },
    SlotOutput(u16),
    /// The borrow loaded the actual record address from persistent storage.
    StaticObjectOutput(u16),
    /// The emitted shared borrow copied its complete word into a fresh private alloca.
    FreshSharedSpill(u16),
    /// A shared reference received the owner word directly, without a spill.
    SharedObjectWord { register: u16, source: u16 },
    /// This projection has already read the element's physical storage.
    LoadedElement(u16),
    /// The native word and the proposed narrow load from that same VBC use.
    ScalarReferenceWord(u16),
    ScalarReferenceLoad(u16),
    /// Actual operands and source registers replaced by a fixed-arity foreign call.
    ForeignInput(u16),
    /// The anchored allocation is the header of this concrete record.
    RecordAllocation { fields: u32 },
    /// The word before C-ABI coercion and the exact operand of the selected call.
    ForeignRecordInput { register: u16, index: u8, fields: u32 },
    ForeignWriteback(u16),
    /// Emitted last so a truncated receipt never describes a complete call.
    ForeignCallResult(u16),
    PassthroughOutput {
        register: u16,
        source: u16,
    },
    FieldOutput {
        register: u16,
        base: u16,
        slot: bool,
    },
    /// The native tuple word selected the field sidecar when present.
    PackedFieldCell { tuple: u16, source: u16, index: u8 },
    /// The selected aggregate copy only copies identity payload words.
    FlatAggregateCopy { source: u16, register: u16, owner: verum_vbc::TypeId },
    /// The emitted object/slot discriminator passes this exact header through.
    CheckedObjectDeref { source: u16, register: u16, owner: verum_vbc::TypeId },
    /// Structural sum cleanup has no user code and releases at most its tuple.
    TupleSumDrop { source: u16, owner: verum_vbc::TypeId },
    PayloadOutput {
        register: u16,
        raw_word: bool,
    },
}
#[derive(Debug, Clone)]
pub(crate) struct ReferenceSite<'ctx> {
    pub instruction: usize,
    pub kind: ReferenceSiteKind,
    pub anchor: Option<verum_llvm::values::InstructionValue<'ctx>>,
}
#[derive(Debug)]
struct StoredReferenceSite {
    instruction: usize,
    kind: ReferenceSiteKind,
    native_instruction: Option<usize>,
}

/// Native instruction positions survive the emission phase without retaining
/// handles that a runtime body replacement may delete. Resolve rehydrates only
/// from the live, sealed body (even an identical re-emission has fresh handles).
#[derive(Debug)]
struct StoredCall {
    instruction: usize,
    destination: u16,
    native_instruction: usize,
    arguments: List<ArgumentView>,
    result_instruction: Option<usize>,
    result_view: ResultView,
}

#[derive(Debug)]
struct SourceBody<'ctx> {
    instance: u32,
    declaration: verum_vbc::FunctionId,
    function: FunctionValue<'ctx>,
    seal: blake3::Hash,
    calls: List<StoredCall>,
    reference_sites: List<StoredReferenceSite>,
    #[cfg(any(test, feature = "iteration-step-diagnostics"))]
    iteration: verum_common::Maybe<iteration_step::Positions>,
}

/// Bounded, compilation-local facts. No register states or printed IR survive
/// capture. The final body check runs before dereferencing any saved call handle.
#[derive(Debug, Default)]
pub(crate) struct NativeCallAuthority<'ctx> {
    bodies: Map<Text, SourceBody<'ctx>>,
    next_instance: u32,
    list_loans: List<(Text, u32,
        List<super::vbc_lowering::instruction_flow::list_loans::CopyUses>,
        verum_common::Maybe<super::vbc_lowering::instruction_flow::list_loans::Reader>)>,
    field_transfers: List<(Text, u32, super::vbc_lowering::instruction_flow::field_transfer::Transfer)>,
    runtime_arrays: List<(Text, u32, List<(verum_vbc::Reg, usize)>)>,
    field_sources: Map<u32, (FunctionValue<'ctx>, verum_vbc::FunctionId)>,
    field_copies: List<(Text, u32, List<super::vbc_lowering::instruction_flow::parameter_fields::Requirement>)>,
    byte_reads: List<(Text, u32, Map<verum_vbc::Reg, (u64, super::array_storage::ReadStorage)>)>,
    slice_readers: List<(Text, u32, Map<verum_vbc::Reg, u64>)>,
    reader_calls: List<(
        Text,
        u32,
        Map<usize, (usize, verum_vbc::FunctionId, u64, super::array_storage::ByteReaderKind)>,
    )>,
    read_calls: List<(Text, u32, Map<usize, private_reads::ReadCall>)>,
    byte_copies: List<(Text, u32,
        verum_common::Set<super::vbc_lowering::instruction_flow::copied_arrays::Read>,
        verum_common::Set<(usize, verum_vbc::Reg)>,
        Map<usize, (verum_vbc::Reg, verum_vbc::FunctionId)>)>,
    pub(super) list_slots: List<(Text, u32, Map<(usize, usize), verum_vbc::Reg>)>,
    list_uses: List<(Text, u32,
        verum_common::Set<super::vbc_lowering::instruction_flow::byte_lists::Obligation>)>,
    receipt_count: usize,
    argument_count: usize,
    reference_count: usize,
}

pub(crate) const MAX_RECEIPTS: usize = 131_072;
pub(crate) const MAX_ARGUMENTS: usize = 1024;
pub(crate) const MAX_ARGUMENT_WORDS: usize = 524_288;
const MAX_BODY_INSTRUCTIONS: usize = 262_144;

/// LLVM assigns !dbg slots across the whole module. Filling in an earlier
/// declaration can renumber a later function's slots without changing a
/// single instruction. Only a complete, trailing numeric attachment qualifies.
/// Keep comments, quoted operands and other metadata byte-for-byte.
fn debug_slot_prefix(line: &str) -> Option<&str> {
    let (prefix, digits) = line.strip_suffix('\n')?.rsplit_once(", !dbg !")?;
    if digits.is_empty()
        || !digits.bytes().all(|digit| digit.is_ascii_digit())
        || prefix.contains(';')
        || prefix.bytes().filter(|&byte| byte == b'"').count() % 2 != 0
    {
        return None;
    }
    Some(prefix)
}

fn hash_body_text(digest: &mut blake3::Hasher, body: &str, locations: usize) {
    if locations != 0 {
        let mut candidate = digest.clone();
        let mut slots = 0;
        for line in body.split_inclusive('\n') {
            if let Some(prefix) = debug_slot_prefix(line) {
                candidate.update(prefix.as_bytes());
                candidate.update(b", !dbg !\0\n");
                slots += 1;
            } else {
                candidate.update(line.as_bytes());
            }
        }
        // Unfamiliar assembly (for example, another metadata attachment
        // after !dbg) retains the original, strict comparison.
        if slots == locations {
            *digest = candidate;
            return;
        }
    }
    digest.update(body.as_bytes());
}

/// Linkage-only demotion is not a change to source-body semantics. Function
/// type/calling convention and the entire body remain part of the seal.
fn body_seal(function: FunctionValue<'_>) -> Option<blake3::Hash> {
    if function.count_basic_blocks() == 0 {
        return None;
    }
    let mut digest = blake3::Hasher::new();
    let debug = function.get_subprogram().is_some();
    let mut locations = 0usize;
    for (index, instruction) in function
        .get_basic_blocks()
        .iter()
        .flat_map(|block| block.get_instructions())
        .enumerate()
    {
        if index == MAX_BODY_INSTRUCTIONS {
            return None;
        }
        if debug && let Some(location) = instruction.get_debug_location() {
            // Context-local identity only, never persisted or dereferenced.
            // Changing or moving an attachment invalidates the source receipt
            // even if LLVM happens to give the new location the old slot.
            digest.update(&index.to_le_bytes());
            digest.update(&(location.as_mut_ptr() as usize).to_le_bytes());
            locations += 1;
        }
    }
    digest.update(&locations.to_le_bytes());
    let printed = function.print_to_string();
    let text = printed.to_str().ok()?;
    let (_, body) = text.split_once("{\n")?;
    digest.update(function.get_type().print_to_string().to_bytes());
    digest.update(&function.get_call_conventions().to_le_bytes());
    for location in std::iter::once(verum_llvm::attributes::AttributeLoc::Function)
        .chain(std::iter::once(
            verum_llvm::attributes::AttributeLoc::Return,
        ))
        .chain((0..function.count_params()).map(verum_llvm::attributes::AttributeLoc::Param))
    {
        let attributes = function.attributes(location);
        digest.update(&(attributes.len() as u64).to_le_bytes());
        for attribute in attributes {
            if attribute.is_string() {
                for bytes in [
                    attribute.get_string_kind_id().to_bytes(),
                    attribute.get_string_value().to_bytes(),
                ] {
                    digest.update(&(bytes.len() as u64).to_le_bytes());
                    digest.update(bytes);
                }
            } else if attribute.is_enum() {
                digest.update(&attribute.get_enum_kind_id().to_le_bytes());
                digest.update(&attribute.get_enum_value().to_le_bytes());
            } else if attribute.is_type() {
                digest.update(&attribute.get_enum_kind_id().to_le_bytes());
                digest.update(attribute.get_type_value().print_to_string().to_bytes());
            } else {
                return None;
            }
        }
    }
    hash_body_text(&mut digest, body, locations);
    Some(digest.finalize())
}

impl<'ctx> NativeCallAuthority<'ctx> {
    pub(crate) fn clear(&mut self) {
        self.bodies.clear();
        self.list_loans.clear();
        self.field_transfers.clear();
        self.field_sources.clear();
        self.runtime_arrays.clear();
        self.field_copies.clear();
        self.byte_reads.clear();
        self.slice_readers.clear();
        self.reader_calls.clear();
        self.read_calls.clear();
        self.byte_copies.clear();
        self.list_slots.clear();
        self.list_uses.clear();
        self.next_instance = 0;
        self.receipt_count = 0;
        self.argument_count = 0;
        self.reference_count = 0;
    }

    pub(crate) fn capture(
        &mut self,
        id: u32,
        function: FunctionValue<'ctx>,
        calls: List<NativeCallReceipt<'ctx>>,
        reference_sites: List<ReferenceSite<'ctx>>,
    ) {
        let Some(seal) = body_seal(function) else {
            return;
        };
        let name: Text = function.get_name().to_string_lossy().as_ref().into();
        let instructions: List<_> = function
            .get_basic_blocks()
            .iter()
            .flat_map(|block| block.get_instructions())
            .collect();
        let positions: Map<usize, usize> = instructions
            .iter()
            .enumerate()
            .map(|(index, instruction)| (instruction.as_value_ref() as usize, index))
            .collect();
        let remaining = MAX_RECEIPTS.saturating_sub(self.receipt_count);
        let mut argument_budget = MAX_ARGUMENT_WORDS.saturating_sub(self.argument_count);
        let calls: List<_> = calls
            .into_iter()
            .filter_map(|receipt| {
                if receipt.arguments.len() > MAX_ARGUMENTS
                    || receipt.arguments.len() > argument_budget
                {
                    return None;
                }
                let native_instruction = *positions.get(&(receipt.call.as_value_ref() as usize))?;
                let instruction = instructions[native_instruction];
                let actual = CallSiteValue::try_from(instruction).ok()?;
                if actual.count_arguments() as usize != receipt.arguments.len() {
                    return None;
                }
                // Saved values are compared as opaque addresses only. Read current
                // operands, never a possibly deleted orphan instruction's contents.
                for (index, argument) in receipt.arguments.iter().enumerate() {
                    if instruction
                        .get_operand(index as u32)?
                        .value()?
                        .as_value_ref()
                        != argument.value.as_value_ref()
                    {
                        return None;
                    }
                }
                let result_instruction = receipt
                    .result
                    .and_then(|value| positions.get(&(value.as_value_ref() as usize)).copied());
                let result_view = if receipt.result.is_some() && result_instruction.is_none() {
                    ResultView::Opaque
                } else {
                    receipt.result_view
                };
                argument_budget -= receipt.arguments.len();
                Some(StoredCall {
                    instruction: receipt.instruction,
                    destination: receipt.destination,
                    native_instruction,
                    arguments: receipt.arguments.into_iter().map(|arg| arg.view).collect(),
                    result_instruction,
                    result_view,
                })
            })
            .take(remaining)
            .collect();
        let reference_sites: List<_> = reference_sites
            .into_iter()
            .filter_map(|site| {
                let native_instruction = match site.anchor {
                    Some(anchor) => Some(*positions.get(&(anchor.as_value_ref() as usize))?),
                    None => None,
                };
                Some(StoredReferenceSite {
                    instruction: site.instruction,
                    kind: site.kind,
                    native_instruction,
                })
            })
            .take(MAX_RECEIPTS.saturating_sub(self.reference_count))
            .collect();
        self.reference_count += reference_sites.len();
        self.receipt_count += calls.len();
        self.argument_count += calls.iter().map(|call| call.arguments.len()).sum::<usize>();
        let instance = self.next_instance;
        let Some(next) = instance.checked_add(1) else { return };
        self.next_instance = next;
        self.bodies.insert(
            name,
            SourceBody {
                instance,
                declaration: verum_vbc::FunctionId(id),
                function,
                seal,
                calls,
                reference_sites,
                #[cfg(any(test, feature = "iteration-step-diagnostics"))]
                iteration: None,
            },
        );
    }

    /// Runtime emission may overwrite VBC bodies after the source pass. Drop
    /// stale candidate evidence before handing the module to later phases.
    pub(crate) fn discard_stale(
        &mut self,
        module: &Module<'ctx>,
    ) -> Map<u32, List<(u32, NativeCallReceipt<'ctx>)>> {
        let valid = self.resolve(module);
        self.bodies.retain(|_, body| {
            let Some(calls) = valid.get(&body.instance) else {
                return false;
            };
            let sites: verum_common::Set<_> =
                calls.iter().map(|(_, call)| call.instruction).collect();
            body.calls.retain(|call| sites.contains(&call.instruction));
            true
        });
        self.receipt_count = self.bodies.values().map(|body| body.calls.len()).sum();
        self.argument_count = self
            .bodies
            .values()
            .flat_map(|body| body.calls.iter())
            .map(|call| call.arguments.len())
            .sum();
        self.reference_count = self
            .bodies
            .values()
            .map(|body| body.reference_sites.len())
            .sum();
        valid
    }

    /// Each physically selected body has its own seal, call edges and reference
    /// sites. Several entries may implement the same VBC declaration.
    pub(crate) fn declarations(&self) -> Map<u32, verum_vbc::FunctionId> {
        self.bodies.values().map(|body| (body.instance, body.declaration)).collect()
    }

    pub(crate) fn resolve_reference_sites(
        &self,
        live: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
    ) -> Map<u32, List<ReferenceSite<'ctx>>> {
        // `live` is the immediately preceding discard_stale snapshot. No edits
        // may occur between these operations; avoid hashing every body twice.
        self.bodies
            .values()
            .filter_map(|body| {
                if !live.contains_key(&body.instance) {
                    return None;
                }
                let current = body.function;
                let instructions: List<_> = current
                    .get_basic_blocks()
                    .iter()
                    .flat_map(|block| block.get_instructions())
                    .collect();
                let sites = body
                    .reference_sites
                    .iter()
                    .filter_map(|site| {
                        Some(ReferenceSite {
                            instruction: site.instruction,
                            kind: site.kind,
                            anchor: match site.native_instruction {
                                Some(index) => Some(*instructions.get(index)?),
                                None => None,
                            },
                        })
                    })
                    .collect();
                Some((body.instance, sites))
            })
            .collect()
    }

    /// Resolve once at the end of native emission, before any consumer edits
    /// bodies. Each body is sealed at most once in this pass, rather than once
    /// per incoming call. The returned evidence is valid for this frozen phase.
    pub(crate) fn resolve(
        &self,
        module: &Module<'ctx>,
    ) -> Map<u32, List<(u32, NativeCallReceipt<'ctx>)>> {
        self.resolve_selected(
            module,
            #[cfg(any(test, feature = "iteration-step-diagnostics"))]
            |_| true,
        )
    }

    fn resolve_selected(
        &self,
        module: &Module<'ctx>,
        #[cfg(any(test, feature = "iteration-step-diagnostics"))]
        selected: impl Fn(u32) -> bool,
    ) -> Map<u32, List<(u32, NativeCallReceipt<'ctx>)>> {
        let live: Map<Text, &SourceBody<'ctx>> = self
            .bodies
            .iter()
            .filter_map(|(name, body)| {
                #[cfg(any(test, feature = "iteration-step-diagnostics"))]
                if !selected(body.instance) {
                    return None;
                }
                let current = module.get_function(name)?;
                (current == body.function && body_seal(current) == Some(body.seal))
                    .then(|| (name.clone(), body))
            })
            .collect();
        live.values()
            .map(|body| {
                let instructions: List<_> = body
                    .function
                    .get_basic_blocks()
                    .iter()
                    .flat_map(|block| block.get_instructions())
                    .collect();
                let calls = body
                    .calls
                    .iter()
                    .filter_map(|stored| {
                        let instruction = *instructions.get(stored.native_instruction)?;
                        let call = CallSiteValue::try_from(instruction).ok()?;
                        let selected = call.get_called_fn_value()?;
                        let name = selected.get_name().to_str().ok()?;
                        let callee = live.get(&Text::from(name))?;
                        if selected != callee.function
                            || call.get_call_convention() != selected.get_call_conventions()
                            || stored.arguments.len() != selected.count_params() as usize
                            || stored.arguments.len() != call.count_arguments() as usize
                        {
                            return None;
                        }
                        let arguments: Option<List<_>> = stored
                            .arguments
                            .iter()
                            .enumerate()
                            .map(|(index, view)| {
                                Some(NativeArgument {
                                    view: if selected.count_attributes(
                                        verum_llvm::attributes::AttributeLoc::Param(index as u32),
                                    ) != 0
                                        || !call
                                            .attributes(
                                                verum_llvm::attributes::AttributeLoc::Param(
                                                    index as u32,
                                                ),
                                            )
                                            .is_empty()
                                    {
                                        view.opaque()
                                    } else {
                                        *view
                                    },
                                    value: instruction.get_operand(index as u32)?.value()?.into(),
                                })
                            })
                            .collect();
                        let result = if let Some(position) = stored.result_instruction {
                            let instruction = *instructions.get(position)?;
                            let ty = instruction.get_type();
                            if !ty.is_int_type() && !ty.is_pointer_type() && !ty.is_float_type() {
                                return None;
                            }
                            // SAFETY: the instruction is freshly retrieved from a live,
                            // sealed body, and its basic scalar type was checked above.
                            Some(unsafe { BasicValueEnum::new(instruction.as_value_ref()) })
                        } else {
                            None
                        };
                        Some((
                            callee.instance,
                            NativeCallReceipt {
                                instruction: stored.instruction,
                                destination: stored.destination,
                                call,
                                arguments: arguments?,
                                result,
                                result_view: if selected
                                    .count_attributes(verum_llvm::attributes::AttributeLoc::Return)
                                    != 0
                                    || !call
                                        .attributes(verum_llvm::attributes::AttributeLoc::Return)
                                        .is_empty()
                                {
                                    ResultView::Opaque
                                } else {
                                    stored.result_view
                                },
                            },
                        ))
                    })
                    .collect();
                (body.instance, calls)
            })
            .collect()
    }
}
