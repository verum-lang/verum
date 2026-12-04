//! A C record pointer addresses its first field. Only a selected managed
//! allocation with that payload footprint supplies a header to skip.
use super::{BodyFacts, NativeCallReceipt, ReferenceSite, ReferenceSiteKind, mixed_inputs};
use crate::llvm::error::{BuildExt, LlvmLoweringError, Result};
use verum_common::{List, Map, Set};
use verum_llvm::{
    AddressSpace,
    context::Context,
    types::BasicTypeEnum,
    values::{
        AnyValueEnum, AsValueRef, BasicValue, BasicValueEnum, FunctionValue,
        InstructionOpcode as Op, InstructionValue, IntValue, PointerValue,
    },
};

pub(super) const C_RECORD_INPUT: u8 = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Header(u32),
    Parameter(usize),
    SharedSpill(usize),
}

fn instruction(value: AnyValueEnum<'_>) -> Option<InstructionValue<'_>> {
    match value {
        AnyValueEnum::InstructionValue(inst) => Some(inst),
        value => BasicValueEnum::try_from(value).ok()?.as_instruction_value(),
    }
}

fn word(inst: InstructionValue<'_>) -> Option<BasicValueEnum<'_>> {
    if let Ok(value) = PointerValue::try_from(inst) {
        return (value.get_type().get_address_space() == AddressSpace::default())
            .then(|| value.into());
    }
    let value = IntValue::try_from(inst).ok()?;
    (value.get_type().get_bit_width() == 64).then(|| value.into())
}

fn operand(inst: InstructionValue<'_>, index: u32) -> Option<BasicValueEnum<'_>> {
    inst.get_operand(index)?.value()
}

fn address_word(ty: BasicTypeEnum<'_>) -> bool {
    match ty {
        BasicTypeEnum::PointerType(pointer) => {
            pointer.get_address_space() == AddressSpace::default()
        }
        BasicTypeEnum::IntType(bits) => bits.get_bit_width() == 64,
        _ => false,
    }
}

struct Budget<'a> {
    total: &'a mut usize,
    local: usize,
}

impl Budget<'_> {
    fn step(&mut self) -> Option<()> {
        *self.total = self.total.checked_sub(1)?;
        self.local = self.local.checked_sub(1)?;
        Some(())
    }
}

/// The register cell must be completely private. A foreign call can change
/// fields through a copy of the object address, but cannot rebind this cell.
fn definitions<'ctx>(
    load: InstructionValue<'ctx>,
    words: &mut List<BasicValueEnum<'ctx>>,
    budget: &mut Budget<'_>,
) -> Option<()> {
    let slot = operand(load, 0)?.as_instruction_value()?;
    if slot.get_opcode() != Op::Alloca || !address_word(slot.get_allocated_type().ok()?) {
        return None;
    }
    let mut usage = slot.get_first_use();
    while let Some(u) = usage {
        budget.step()?;
        let user = instruction(u.get_user())?;
        match user.get_opcode() {
            Op::Load if user.get_volatile().ok() == Some(false) => {}
            Op::Store
                if user.get_volatile().ok() == Some(false)
                    && operand(user, 1)?.as_value_ref() == slot.as_value_ref()
                    && operand(user, 0)?.as_value_ref() != slot.as_value_ref()
                    && address_word(operand(user, 0)?.get_type()) => {}
            _ => return None,
        }
        usage = u.get_next_use();
    }
    let mut pending = List::new();
    pending.push((load.get_parent()?, load.get_previous_instruction()));
    let mut seen_predecessors = Set::new();
    while let Some((block, mut cursor)) = pending.pop() {
        while let Some(inst) = cursor {
            budget.step()?;
            if inst.get_opcode() == Op::Store
                && operand(inst, 1)?.as_value_ref() == slot.as_value_ref()
            {
                words.push(operand(inst, 0)?);
                break;
            }
            cursor = inst.get_previous_instruction();
        }
        if cursor.is_some() {
            continue;
        }
        // Every incoming control path must define the word before this load.
        let mut usage = Some(block.get_first_use()?);
        while let Some(u) = usage {
            budget.step()?;
            let branch = instruction(u.get_user())?;
            let parent = branch.get_parent()?;
            if parent.get_terminator() != Some(branch) {
                return None;
            }
            if seen_predecessors.insert(parent) {
                pending.push((parent, Some(branch)));
            }
            usage = u.get_next_use();
        }
    }
    Some(())
}

fn origin(
    input: BasicValueEnum<'_>,
    function: FunctionValue<'_>,
    producers: &Map<usize, Origin>,
    remaining: &mut usize,
) -> Option<Origin> {
    let mut words = List::new();
    words.push(input);
    let mut visited = Set::new();
    let mut result = None;
    let mut budget = Budget {
        total: remaining,
        local: 8192,
    };
    while let Some(value) = words.pop() {
        budget.step()?;
        if !address_word(value.get_type()) {
            return None;
        }
        let key = value.as_value_ref() as usize;
        if !visited.insert(key) {
            continue;
        }
        let found = if let Some(&producer) = producers.get(&key) {
            producer
        } else if let Some(inst) = value.as_instruction_value() {
            match inst.get_opcode() {
                Op::IntToPtr | Op::PtrToInt if word(inst).is_some() => {
                    words.push(operand(inst, 0)?);
                }
                Op::Load => definitions(inst, &mut words, &mut budget)?,
                _ => return None,
            }
            continue;
        } else {
            Origin::Parameter(function.get_param_iter().position(|param| param == value)?)
        };
        if result.is_some_and(|previous| previous != found) {
            return None;
        }
        result = Some(found);
    }
    result
}

/// A selected caller may forward its original parameter past an opaque call.
/// Only loads from a private cell with the same reaching word on every path
/// preserve that identity. Changed or address-taken storage proves nothing.
pub(super) fn forwarded_parameter(
    receipt: &NativeCallReceipt<'_>,
    index: usize,
    budget: &mut usize,
) -> Option<usize> {
    let argument = receipt.arguments.get(index)?;
    if !matches!(argument.view, super::ArgumentView::Register(_)) {
        return None;
    }
    // SAFETY: the authority already validated the call in the sealed source body.
    let call = unsafe { InstructionValue::new(receipt.call.as_value_ref()) };
    let actual = operand(call, u32::try_from(index).ok()?)?;
    if actual.as_value_ref() != argument.value.as_value_ref() {
        return None;
    }
    original_parameter(call, actual, budget)
}

pub(super) fn original_parameter(
    anchor: InstructionValue<'_>,
    actual: BasicValueEnum<'_>,
    budget: &mut usize,
) -> Option<usize> {
    let function = anchor.get_parent()?.get_parent()?;
    match origin(actual, function, &Map::new(), budget)? {
        Origin::Parameter(parameter) => Some(parameter),
        _ => None,
    }
}

pub(super) struct Edit<'ctx> {
    call: InstructionValue<'ctx>,
    index: u32,
    /// Word copied into the private borrow before this exact call.
    spilled: Option<BasicValueEnum<'ctx>>,
}

/// Collect all addresses from sealed bodies before changing a native operand.
pub(super) fn plan<'ctx>(
    sites: &Map<u32, List<ReferenceSite<'ctx>>>,
    calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
    bodies: &Map<u32, BodyFacts>,
) -> List<Edit<'ctx>> {
    let mut producers = Map::new();
    let mut spills = Map::new();
    for site in sites.values().flatten() {
        let Some(anchor) = site.anchor else {
            continue;
        };
        match site.kind {
            ReferenceSiteKind::RecordAllocation { fields } => {
                producers.insert(anchor.as_value_ref() as usize, Origin::Header(fields));
            }
            ReferenceSiteKind::FreshSharedSpill(_) if anchor.get_opcode() == Op::Store => {
                if let (Some(value), Some(slot)) = (operand(anchor, 0), operand(anchor, 1))
                    && address_word(value.get_type())
                    && slot
                        .as_instruction_value()
                        .is_some_and(|inst| inst.get_opcode() == Op::Alloca)
                {
                    let key = slot.as_value_ref() as usize;
                    producers.insert(key, Origin::SharedSpill(key));
                    spills.insert(key, value);
                }
            }
            _ => {}
        }
    }
    let mut edits = List::new();
    let mut demands = List::new();
    let mut budget = 1_000_000;
    for (&id, sites) in sites {
        let targets: Map<_, _> = sites
            .iter()
            .filter_map(|s| {
                matches!(s.kind, ReferenceSiteKind::ForeignCallResult(_))
                    .then_some((s.instruction, s.anchor?))
            })
            .collect();
        for site in sites {
            let ReferenceSiteKind::ForeignRecordInput { index, fields, .. } = site.kind else {
                continue;
            };
            let Some(&call) = targets.get(&site.instruction) else {
                continue;
            };
            let Some(input) = site.anchor.and_then(word) else {
                continue;
            };
            let Some(function) = call.get_parent().and_then(|b| b.get_parent()) else {
                continue;
            };
            match origin(input, function, &producers, &mut budget) {
                Some(Origin::Header(actual)) if actual == fields => edits.push(Edit {
                    call,
                    index: u32::from(index),
                    spilled: None,
                }),
                Some(Origin::Parameter(param)) => demands.push((id, param, fields)),
                _ => {}
            }
        }
    }
    // A private forwarding function may receive both kinds of address. Its
    // ordinary callers adapt only their own boxed operands. Any additional
    // observation of the original parameter forbids changing its convention.
    let mut incoming = Map::<_, List<_>>::new();
    for (&caller, receipts) in calls {
        for (target, receipt) in receipts {
            incoming.entry(*target).or_default().push((caller, receipt));
        }
    }
    let mut visited = Set::new();
    while let Some((id, param, fields)) = demands.pop() {
        if !visited.insert((id, param, fields))
            || bodies
                .get(&id)
                .and_then(|body| body.parameter_uses.get(param))
                != Some(&C_RECORD_INPUT)
        {
            continue;
        }
        let Some(edges) = incoming.get(&id) else {
            continue;
        };
        let Some(function) = edges
            .first()
            .and_then(|(_, edge)| edge.call.get_called_fn_value())
        else {
            continue;
        };
        let users = edges
            .iter()
            .map(|(_, r)| r.call.as_value_ref() as usize)
            .collect();
        if !mixed_inputs::all_uses_are_calls(function, &users) {
            continue;
        }
        for &(caller, edge) in edges {
            let Some(arg) = edge.arguments.get(param) else {
                continue;
            };
            let Ok(value) = BasicValueEnum::try_from(arg.value) else {
                continue;
            };
            // SAFETY: the sealed receipt identifies this actual LLVM call.
            let call = unsafe { InstructionValue::new(edge.call.as_value_ref()) };
            let Some(function) = call.get_parent().and_then(|b| b.get_parent()) else {
                continue;
            };
            let source = origin(value, function, &producers, &mut budget);
            let mut spilled = None;
            let source = if let Some(Origin::SharedSpill(key)) = source
                && bodies
                    .get(&caller)
                    .and_then(|b| b.private_foreign_spills.get(&edge.instruction))
                    == Some(&(id, param))
                && let Some(&original) = spills.get(&key)
            {
                // There was no intervening operation or other incoming edge
                // between this private initialization and its sole argument.
                spilled = Some(original);
                origin(original, function, &producers, &mut budget)
            } else {
                source
            };
            match source {
                Some(Origin::Header(actual)) if actual == fields => edits.push(Edit {
                    call,
                    index: param as u32,
                    spilled,
                }),
                Some(Origin::Parameter(next)) if spilled.is_none() => {
                    demands.push((caller, next, fields))
                }
                _ => {}
            }
        }
    }
    edits
}

pub(super) fn apply<'ctx>(context: &'ctx Context, operands: List<Edit<'ctx>>) -> Result<()> {
    let builder = context.create_builder();
    let offset = context
        .i64_type()
        .const_int(verum_common::layout::OBJECT_HEADER_SIZE, false);
    let mut seen = Set::new();
    for Edit {
        call,
        index,
        spilled,
    } in operands
    {
        if !seen.insert((call.as_value_ref() as usize, index)) {
            continue;
        }
        builder.position_before(&call);
        let actual = operand(call, index)
            .filter(|v| address_word(v.get_type()))
            .ok_or_else(|| {
                LlvmLoweringError::internal("foreign record argument lost its address word")
            })?;
        let base = match spilled.unwrap_or(actual) {
            BasicValueEnum::PointerValue(base) => base,
            BasicValueEnum::IntValue(bits) => builder
                .build_int_to_ptr(
                    bits,
                    context.ptr_type(AddressSpace::default()),
                    "ffi_record_owner",
                )
                .or_llvm_err()?,
            _ => return Err(LlvmLoweringError::internal("invalid foreign record source")),
        };
        // SAFETY: the sealed producer allocated a header and this declared payload.
        let payload =
            unsafe { builder.build_gep(context.i8_type(), base, &[offset], "ffi_record_fields") }
                .or_llvm_err()?;
        let projected: BasicValueEnum<'_> = if actual.is_pointer_value() {
            payload.into()
        } else {
            builder
                .build_ptr_to_int(payload, context.i64_type(), "ffi_record_address")
                .or_llvm_err()?
                .into()
        };
        if !call.set_operand(index, projected) {
            return Err(LlvmLoweringError::internal(
                "foreign record operand disappeared",
            ));
        }
    }
    Ok(())
}
