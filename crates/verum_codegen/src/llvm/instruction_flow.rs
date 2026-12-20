//! One bounded instruction-index graph for native block boundaries and reachability.
//! TryBegin contributes its handler edge even when the throwing operation is an
//! indirect call. This is conservative reachability, never proof that a call succeeds.
#[path = "instruction_flow/callable.rs"]
pub(super) mod callable;
#[path = "instruction_flow/tables.rs"]
mod tables;
#[path = "instruction_flow/local_tables.rs"]
mod local_tables;
#[path = "instruction_flow/scalar_lists.rs"]
mod scalar_lists;
#[path = "instruction_flow/copied_arrays.rs"]
pub(in crate::llvm) mod copied_arrays;
#[path = "instruction_flow/parameter_fields.rs"]
pub(in crate::llvm) mod parameter_fields;
#[path = "instruction_flow/runtime_arrays.rs"]
pub(in crate::llvm) mod runtime_arrays;
#[path = "instruction_flow/field_transfer.rs"]
pub(in crate::llvm) mod field_transfer;
#[path = "instruction_flow/list_loans.rs"]
pub(in crate::llvm) mod list_loans;
#[path = "instruction_flow/packed.rs"]
mod packed;
#[path = "instruction_flow/byte_lists.rs"]
pub(in crate::llvm) mod byte_lists;
#[path = "instruction_flow/foreign.rs"]
pub(in crate::llvm) mod foreign;
#[path = "instruction_flow/integer.rs"]
mod integer;
#[path = "instruction_flow/scalars.rs"]
pub(in crate::llvm) mod scalars;
#[path = "instruction_flow/type_tests.rs"]
pub(super) mod type_tests;

use super::{LlvmLoweringError, Result};
use verum_common::List;
use verum_vbc::{Instruction, VbcModule};

pub(in crate::llvm) struct InstructionFlow {
    pub starts: List<usize>,
    pub reachable: List<bool>,
    pub entry_is_target: bool,
}

enum Edges<'a> {
    Next,
    Stop,
    Jump(i32),
    Branch(i32),
    Switch {
        default: i32,
        cases: &'a [(u32, i32)],
    },
}
impl<'a> Edges<'a> {
    fn of(instruction: &'a Instruction) -> Self {
        match instruction {
            Instruction::Jmp { offset } => Self::Jump(*offset),
            Instruction::JmpIf { offset, .. }
            | Instruction::JmpNot { offset, .. }
            | Instruction::JmpCmp { offset, .. } => Self::Branch(*offset),
            Instruction::TryBegin { handler_offset } => Self::Branch(*handler_offset),
            Instruction::Switch {
                default_offset,
                cases,
                ..
            } => Self::Switch {
                default: *default_offset,
                cases,
            },
            Instruction::Ret { .. }
            | Instruction::RetV
            | Instruction::TailCall { .. }
            | Instruction::Panic { .. }
            | Instruction::PanicValue { .. }
            | Instruction::PanicAt { .. }
            | Instruction::Trap
            | Instruction::Unreachable
            | Instruction::Throw { .. }
            | Instruction::RethrowException => Self::Stop,
            Instruction::Extended { sub_op, .. }
                if matches!(verum_vbc::instruction::ExtendedSubOpcode::from_byte(*sub_op),
                    Some(verum_vbc::instruction::ExtendedSubOpcode::ProcessExit
                        | verum_vbc::instruction::ExtendedSubOpcode::RethrowException)) =>
            {
                Self::Stop
            }
            _ => Self::Next,
        }
    }
    fn successors(&self, pc: usize, count: usize, mut visit: impl FnMut(usize)) -> Result<()> {
        let target = |offset: i32| {
            pc.checked_add_signed(offset as isize)
                .filter(|target| *target <= count)
                .ok_or_else(|| {
                    LlvmLoweringError::unsupported(format!(
                        "native control-flow target is outside the function at instruction {pc}"
                    ))
                })
        };
        match self {
            Self::Next => visit(pc + 1),
            Self::Stop => (),
            Self::Jump(offset) => visit(target(*offset)?),
            Self::Branch(offset) => {
                visit(target(*offset)?);
                visit(pc + 1);
            }
            Self::Switch { default, cases } => {
                visit(target(*default)?);
                for (_, offset) in *cases {
                    visit(target(*offset)?);
                }
            }
        }
        Ok(())
    }
}

/// Follow this particular field borrow, including copies that survive a write
/// to the original register. A write kills the old value only on its own path.
/// Each reachable (instruction, alias register) pair is queued at most once.
pub(in crate::llvm) fn field_borrow_needs_address(
    body: &[Instruction],
    producer: usize,
    seed: verum_vbc::Reg,
) -> Result<bool> {
    use verum_vbc::Instruction as I;

    const MAX_ALIAS_STATES: usize = 262_144;
    let start = (producer + 1, seed);
    let mut pending = List::from_iter([start]);
    let mut visited = verum_common::Set::from_iter([start]);
    while let Some((pc, live)) = pending.pop() {
        let Some(op) = body.get(pc) else { continue };
        let mut copied_to = None;
        match op {
            I::Ret { value } if *value == live => return Ok(true),
            I::Deref { ref_reg, .. } if *ref_reg == live => return Ok(true),
            I::Mov { dst, src } if *src == live => copied_to = Some(*dst),
            I::CbgrExtended { sub_op, operands }
                if let Ok(Some([dst, src])) = super::super::instruction::place_alias(*sub_op, operands) =>
            {
                if src == live {
                    if dst != live {
                        copied_to = Some(dst);
                    }
                } else if dst == live {
                    continue;
                }
            }
            I::Mov { dst, .. } | I::Deref { dst, .. } | I::DropTyped { src: dst, .. }
            | I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } | I::LoadUnit { dst }
            | I::CvtIF { dst, .. } | I::CvtFI { dst, .. } | I::CvtIC { dst, .. }
            | I::CvtCI { dst, .. } | I::CvtBI { dst, .. }
            | I::CvtToI { dst, .. } | I::CvtToF { dst, .. }
            | I::GetF { dst, .. } | I::Call { dst, .. } | I::CallM { dst, .. }
            | I::CallG { dst, .. } | I::CallClosure { dst, .. } | I::CallClosureTyped { dst, .. }
            | I::CallV { dst, .. } | I::CallC { dst, .. } | I::CallR { dst, .. }
            // An allocation may reuse a field-borrow temporary for the
            // returned record. Only copies of the old borrow survive.
            | I::New { dst, .. } | I::NewG { dst, .. }
            | I::MakeVariant { dst, .. } | I::MakeVariantTyped { dst, .. }
                if *dst == live => continue,
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefField as u8
                    && verum_vbc::encoding::decode_reg(operands, &mut 0).ok() == Some(live) =>
            {
                continue;
            }
            _ if op.intrinsic_result_type().is_some_and(|(dst, _)| dst == live) => continue,
            _ => {}
        }
        let mut exhausted = false;
        Edges::of(op).successors(pc, body.len(), |next| {
            for reg in std::iter::once(live).chain(copied_to) {
                if !exhausted && visited.insert((next, reg)) {
                    if visited.len() > MAX_ALIAS_STATES {
                        exhausted = true;
                        break;
                    }
                    pending.push((next, reg));
                }
            }
        })?;
        if exhausted {
            return Err(LlvmLoweringError::unsupported("native field-borrow analysis limit"));
        }
    }
    Ok(false)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::llvm) enum SlotAddressFate {
    Dropped,
    DerefedHere,
    StoredThrough,
    Returned,
}

/// Follow a call's returned slot-address register along the caller's CFG,
/// killing overwritten registers only on paths that actually overwrite them.
/// Any path that dereferences, stores through, or returns the slot address
/// prevents a caller-side value load; register reuse on the same path does not.
pub(in crate::llvm) fn caller_slot_address_fate(
    body: &[Instruction],
    call_pc: usize,
    seed: verum_vbc::Reg,
) -> SlotAddressFate {
    use verum_vbc::Instruction as I;

    const MAX_ALIAS_STATES: usize = 262_144;
    let start = (call_pc + 1, seed);
    let mut pending = List::from_iter([start]);
    let mut visited = verum_common::Set::from_iter([start]);
    while let Some((pc, live)) = pending.pop() {
        let Some(op) = body.get(pc) else { continue };
        let mut copied_to = None;
        match op {
            I::Deref { ref_reg, .. } if *ref_reg == live => return SlotAddressFate::DerefedHere,
            I::DerefMut { ref_reg, .. } if *ref_reg == live => return SlotAddressFate::StoredThrough,
            I::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::Replace as u8 =>
            {
                let mut pos = 0;
                let dst = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                let place = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                if place == Some(live) {
                    return SlotAddressFate::StoredThrough;
                }
                if dst == Some(live) {
                    continue;
                }
            }
            I::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::Swap as u8 =>
            {
                let mut pos = 0;
                let left = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                let right = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                if left == Some(live) || right == Some(live) {
                    return SlotAddressFate::StoredThrough;
                }
            }
            I::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::DerefMutRaw as u8 =>
            {
                if verum_vbc::encoding::decode_reg(operands, &mut 0).ok() == Some(live) {
                    return SlotAddressFate::StoredThrough;
                }
            }
            I::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::DerefScalarRef as u8 =>
            {
                let mut pos = 0;
                let dst = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                let src = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                if src == Some(live) {
                    return SlotAddressFate::DerefedHere;
                }
                if dst == Some(live) {
                    continue;
                }
            }
            I::Ret { value } if *value == live => return SlotAddressFate::Returned,
            I::Mov { dst, src } if *src == live => {
                if *dst != live {
                    copied_to = Some(*dst);
                }
            }
            I::CbgrExtended { sub_op, operands }
                if let Ok(Some([dst, src])) = super::super::instruction::place_alias(*sub_op, operands) =>
            {
                if src == live {
                    if dst != live {
                        copied_to = Some(dst);
                    }
                } else if dst == live {
                    continue;
                }
            }
            I::Mov { dst, .. } | I::Deref { dst, .. } | I::DropTyped { src: dst, .. }
            | I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } | I::LoadK { dst, .. }
            | I::LoadF { dst, .. } | I::LoadTrue { dst } | I::LoadFalse { dst }
            | I::LoadUnit { dst } | I::LoadNil { dst }
            | I::CvtIF { dst, .. } | I::CvtFI { dst, .. } | I::CvtIC { dst, .. }
            | I::CvtCI { dst, .. } | I::CvtBI { dst, .. }
            | I::CvtToI { dst, .. } | I::CvtToF { dst, .. }
            | I::GetF { dst, .. } | I::GetE { dst, .. } | I::Len { dst, .. }
            | I::BinaryI { dst, .. } | I::BinaryF { dst, .. }
            | I::CmpI { dst, .. } | I::CmpU { dst, .. } | I::CmpF { dst, .. } | I::CmpG { dst, .. }
            | I::Call { dst, .. } | I::CallM { dst, .. } | I::CallG { dst, .. }
            | I::CallClosure { dst, .. } | I::CallClosureTyped { dst, .. }
            | I::CallV { dst, .. } | I::CallC { dst, .. } | I::CallR { dst, .. }
            | I::New { dst, .. } | I::NewG { dst, .. } | I::NewList { dst, .. }
            | I::MakeVariant { dst, .. } | I::MakeVariantTyped { dst, .. }
            | I::GetVariantData { dst, .. } | I::GetVariantDataRef { dst, .. }
            | I::IsVar { dst, .. } | I::AsVar { dst, .. } | I::IsType { dst, .. }
                if *dst == live => continue,
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefField as u8
                    && verum_vbc::encoding::decode_reg(operands, &mut 0).ok() == Some(live) =>
            {
                continue;
            }
            _ if op.intrinsic_result_type().is_some_and(|(dst, _)| dst == live) => continue,
            _ => {}
        }
        let mut exhausted = false;
        let step = Edges::of(op).successors(pc, body.len(), |next| {
            for reg in std::iter::once(live).chain(copied_to) {
                if !exhausted && visited.insert((next, reg)) {
                    if visited.len() > MAX_ALIAS_STATES {
                        exhausted = true;
                        break;
                    }
                    pending.push((next, reg));
                }
            }
        });
        if exhausted || step.is_err() {
            return SlotAddressFate::DerefedHere;
        }
    }
    SlotAddressFate::Dropped
}

/// Start and exclusive end of the typed drops in each exceptional rethrow
/// prefix. The bytecode validator enforces the single exceptional entry.
pub(in crate::llvm) fn unwind_cleanup_ranges(body: &[Instruction]) -> verum_common::Map<usize, usize> {
    let handler_entries: verum_common::Set<_> = body.iter().enumerate()
        .filter_map(|(pc, op)| match op {
            Instruction::TryBegin { handler_offset } => pc.checked_add_signed(*handler_offset as isize),
            _ => None,
        })
        .collect();
    let mut ranges = verum_common::Map::new();
    let mut first_drop = None;
    for (pc, instruction) in body.iter().enumerate() {
        if matches!(instruction, Instruction::DropTyped { .. }) {
            first_drop.get_or_insert(pc);
        } else if let Some(start) = first_drop.take()
            && matches!(instruction, Instruction::RethrowException)
            && handler_entries.contains(&start)
        {
            ranges.insert(start, pc);
        }
    }
    ranges
}

pub(in crate::llvm) fn has_linear_fallthrough(body: &[Instruction]) -> bool {
    let Some((last, prefix)) = body.split_last() else { return false };
    prefix.iter().all(|op| matches!(Edges::of(op), Edges::Next))
        && matches!(Edges::of(last), Edges::Next | Edges::Stop)
}

impl InstructionFlow {
    /// One instruction may end the same lexical provide on several mutually
    /// exclusive paths. Intern the active scopes so each reachable program
    /// counter is visited once, even with loops or deeply nested providers.
    pub fn check_context_scopes(&self, instructions: &[Instruction]) -> Result<()> {
        if !instructions.iter().any(|op| matches!(op, Instruction::CtxEnd)) {
            return Ok(());
        }
        let count = instructions.len();
        let mut entries = List::from_elem(None, self.reachable.len());
        let mut pending = List::from_iter([0usize]);
        let mut parents = List::from_iter([0usize]);
        let mut scopes = verum_common::Map::new();
        entries[0] = Some(0usize);
        while let Some(pc) = pending.pop() {
            if pc == count { continue; }
            let incoming = entries[pc].expect("queued context entry");
            let active = match &instructions[pc] {
                Instruction::CtxProvide { ctx_type, .. }
                | Instruction::ProvideContextMethods { ctx_type, .. } => {
                    *scopes.entry((incoming, *ctx_type)).or_insert_with(|| {
                        let id = parents.len();
                        parents.push(incoming);
                        id
                    })
                }
                Instruction::CtxEnd if incoming == 0 => return Err(
                    LlvmLoweringError::unsupported(format!("CtxEnd without a reachable CtxProvide at instruction {pc}"))
                ),
                Instruction::CtxEnd => parents[incoming],
                _ => incoming,
            };
            let mut mismatch = None;
            Edges::of(&instructions[pc]).successors(pc, count, |next| {
                match entries[next] {
                    Some(previous) if previous != active => mismatch = Some(next),
                    Some(_) => (),
                    None => {
                        entries[next] = Some(active);
                        pending.push(next);
                    }
                }
            })?;
            if let Some(next) = mismatch {
                return Err(LlvmLoweringError::unsupported(format!(
                    "incompatible lexical context scopes reach instruction {next}"
                )));
            }
        }
        Ok(())
    }

    /// Propagate facts through the same reachable blocks used by the emitter.
    /// Recovery has a separate entry state: the throwing instruction can be
    /// anywhere inside the protected body.
    fn propagate<State: Clone>(
        &self,
        instructions: &[Instruction],
        entry: State,
        recovery: &State,
        mut visit: impl FnMut(std::ops::Range<usize>, &mut State),
        mut merge: impl FnMut(&mut State, &State) -> bool,
    ) -> Result<()> {
        let mut entries = List::from_iter(self.starts.iter().map(|_| None));
        entries[0] = Some(entry);
        let mut pending = List::from_iter([0usize]);
        let mut queued = List::from_elem(false, self.starts.len());
        queued[0] = true;
        while let Some(block) = pending.pop() {
            queued[block] = false;
            let mut state = entries[block].clone().expect("reachable incoming edge");
            let start = self.starts[block];
            let limit = self.starts.get(block + 1).copied().unwrap_or(instructions.len());
            let end = (start..limit).find(|&pc| !self.reachable[pc]).unwrap_or(limit);
            if start == end { continue; }
            visit(start..end, &mut state);
            let last = end - 1;
            let handler = match instructions[last] {
                Instruction::TryBegin { handler_offset } => last.checked_add_signed(handler_offset as isize),
                _ => None,
            };
            Edges::of(&instructions[last]).successors(last, instructions.len(), |next| {
                let Ok(successor) = self.starts.binary_search(&next) else { return };
                let offered = if handler == Some(next) { recovery } else { &state };
                let changed = if let Some(previous) = &mut entries[successor] {
                    merge(previous, offered)
                } else {
                    entries[successor] = Some(offered.clone());
                    true
                };
                if changed && !queued[successor] {
                    queued[successor] = true;
                    pending.push(successor);
                }
            })?;
        }
        Ok(())
    }

}

/// CFG-proven variant tag fact for a register at a specific `AsVar` /
/// `GetVariantData` instruction, derived strictly from dominating `IsVar`
/// branch edges across all reachable predecessors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) enum ProvenVariantTag {
    /// Every reachable path reached this instruction through the TRUE edge of `IsVar(v, tag)`.
    Is(u32),
    /// Every reachable path reached this instruction through the FALSE edge of `IsVar(v, tag)`.
    IsNot(u32),
}

impl InstructionFlow {
    /// Compute edge-sensitive proven variant tags for `AsVar` and `GetVariantData`
    /// instructions using the same reachable block CFG as LLVM lowering.
    ///
    /// A join of distinct or unknown incoming facts drops to unknown, so an `Err`
    /// branch or merged block can never inherit the `Ok` arm's type (T1441 / T5577).
    pub(in crate::llvm) fn proven_variant_tags(
        &self,
        instructions: &[Instruction],
    ) -> Result<verum_common::Map<usize, ProvenVariantTag>> {
        use crate::llvm::array_storage::operands::{Assignment, Operands};
        use verum_common::Map;

        if !instructions
            .iter()
            .any(|op| matches!(op, Instruction::AsVar { .. } | Instruction::GetVariantData { .. }))
        {
            return Ok(Map::new());
        }

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum TagFact {
            Known(ProvenVariantTag),
            Unknown,
        }

        #[derive(Clone, Default)]
        struct TagState {
            tags: Map<u16, TagFact>,
            conds: Map<u16, (u16, u32)>,
        }

        fn kill_reg(state: &mut TagState, reg: u16) {
            state.tags.remove(&reg);
            state.conds.retain(|&cond, &mut (variant, _)| cond != reg && variant != reg);
        }

        fn step_instruction(state: &mut TagState, op: &Instruction) {
            match op {
                Instruction::IsVar { dst, value, tag } => {
                    kill_reg(state, dst.0);
                    state.conds.insert(dst.0, (value.0, *tag));
                }
                Instruction::Mov { dst, src } => {
                    let carried = state.tags.get(&src.0).copied();
                    kill_reg(state, dst.0);
                    if let Some(fact) = carried {
                        state.tags.insert(dst.0, fact);
                    }
                }
                Instruction::AsVar { dst, .. } => {
                    kill_reg(state, dst.0);
                }
                Instruction::SetVariantData { variant, .. } => {
                    kill_reg(state, variant.0);
                }
                Instruction::Jmp { .. }
                | Instruction::JmpIf { .. }
                | Instruction::JmpNot { .. }
                | Instruction::JmpCmp { .. }
                | Instruction::Ret { .. }
                | Instruction::RetV
                | Instruction::Throw { .. }
                | Instruction::Nop
                | Instruction::TryBegin { .. }
                | Instruction::TryEnd => {}
                other => match Operands::for_returned_projection(other) {
                    Some(decoded) => match decoded.assignment {
                        Assignment::None => {}
                        Assignment::Overwrite(dst) | Assignment::Allocate(dst) => {
                            kill_reg(state, dst.0);
                        }
                        Assignment::OverwritePair(a, b) => {
                            kill_reg(state, a.0);
                            kill_reg(state, b.0);
                        }
                        Assignment::OverwriteRange(range) => {
                            for reg in range.iter() {
                                kill_reg(state, reg.0);
                            }
                        }
                        Assignment::Move(dst, src) => {
                            let carried = state.tags.get(&src.0).copied();
                            kill_reg(state, dst.0);
                            if let Some(fact) = carried {
                                state.tags.insert(dst.0, fact);
                            }
                        }
                    },
                    None => {
                        // Conservative fallback for instructions whose register
                        // writes are not decoded by `Operands`.
                        state.tags.clear();
                        state.conds.clear();
                    }
                },
            }
        }

        fn merge_state(previous: &mut TagState, offered: &TagState) -> bool {
            let mut changed = false;
            for (reg, fact) in previous.tags.iter_mut() {
                if *fact == TagFact::Unknown {
                    continue;
                }
                if offered.tags.get(reg) != Some(fact) {
                    *fact = TagFact::Unknown;
                    changed = true;
                }
            }
            for (&reg, _) in &offered.tags {
                if !previous.tags.contains_key(&reg) {
                    previous.tags.insert(reg, TagFact::Unknown);
                    changed = true;
                }
            }
            let before_conds = previous.conds.len();
            previous
                .conds
                .retain(|k, v| offered.conds.get(k) == Some(v));
            if previous.conds.len() != before_conds {
                changed = true;
            }
            changed
        }

        let mut entries: List<Option<TagState>> = self.starts.iter().map(|_| None).collect();
        if entries.is_empty() {
            return Ok(Map::new());
        }
        entries[0] = Some(TagState::default());
        let mut pending = List::from_iter([0usize]);
        let mut queued = List::from_elem(false, self.starts.len());
        queued[0] = true;

        while let Some(block) = pending.pop() {
            queued[block] = false;
            let mut state = entries[block].clone().expect("reachable incoming edge");
            let start = self.starts[block];
            let limit = self.starts.get(block + 1).copied().unwrap_or(instructions.len());
            let end = (start..limit).find(|&pc| !self.reachable[pc]).unwrap_or(limit);
            if start == end {
                continue;
            }
            for pc in start..end {
                step_instruction(&mut state, &instructions[pc]);
            }
            let last = end - 1;
            let handler = match instructions[last] {
                Instruction::TryBegin { handler_offset } => {
                    last.checked_add_signed(handler_offset as isize)
                }
                _ => None,
            };
            let branch_refinement = match instructions[last] {
                Instruction::JmpIf { cond, offset } => state.conds.get(&cond.0).copied().map(
                    |(variant, tag)| {
                        let taken = last.checked_add_signed(offset as isize);
                        (variant, tag, taken, true)
                    },
                ),
                Instruction::JmpNot { cond, offset } => state.conds.get(&cond.0).copied().map(
                    |(variant, tag)| {
                        let taken = last.checked_add_signed(offset as isize);
                        (variant, tag, taken, false)
                    },
                ),
                _ => None,
            };

            Edges::of(&instructions[last]).successors(last, instructions.len(), |next| {
                let Ok(successor) = self.starts.binary_search(&next) else {
                    return;
                };
                let offered = if handler == Some(next) {
                    TagState::default()
                } else {
                    let mut edge_state = state.clone();
                    if let Some((variant, tag, taken, taken_is_true)) = branch_refinement {
                        let is_taken = taken == Some(next);
                        let is_fallthrough = next == last + 1;
                        if is_taken != is_fallthrough {
                            let proven = if is_taken == taken_is_true {
                                ProvenVariantTag::Is(tag)
                            } else {
                                ProvenVariantTag::IsNot(tag)
                            };
                            edge_state.tags.insert(variant, TagFact::Known(proven));
                        }
                    }
                    edge_state
                };
                let changed = if let Some(previous) = &mut entries[successor] {
                    merge_state(previous, &offered)
                } else {
                    entries[successor] = Some(offered);
                    true
                };
                if changed && !queued[successor] {
                    queued[successor] = true;
                    pending.push(successor);
                }
            })?;
        }

        let mut out = Map::new();
        for (block, entry) in entries.into_iter().enumerate() {
            let Some(mut state) = entry else { continue };
            let start = self.starts[block];
            let limit = self.starts.get(block + 1).copied().unwrap_or(instructions.len());
            let end = (start..limit).find(|&pc| !self.reachable[pc]).unwrap_or(limit);
            for pc in start..end {
                match &instructions[pc] {
                    Instruction::AsVar { value, .. } => {
                        if let Some(TagFact::Known(proven)) = state.tags.get(&value.0).copied() {
                            out.insert(pc, proven);
                        }
                    }
                    Instruction::GetVariantData { variant, .. } => {
                        if let Some(TagFact::Known(proven)) = state.tags.get(&variant.0).copied() {
                            out.insert(pc, proven);
                        }
                    }
                    _ => {}
                }
                step_instruction(&mut state, &instructions[pc]);
            }
        }
        Ok(out)
    }

    pub fn build(module: &VbcModule, instructions: &[Instruction]) -> Result<Self> {
        let mut starts = List::new();
        let mut reachable = List::new();
        let count = instructions
            .len()
            .checked_add(1)
            .ok_or_else(|| LlvmLoweringError::unsupported("native instruction count overflow"))?;
        for storage in [&mut starts, &mut reachable] {
            storage.try_reserve_exact(count).map_err(|_| {
                LlvmLoweringError::unsupported("native control-flow allocation limit")
            })?;
        }
        starts.resize(count, false);
        reachable.resize(count, false);
        starts[0] = true;
        let mut entry_is_target = false;
        // Validate every structural target, including dead instructions. Being
        // unreachable does not make malformed bytecode admissible.
        for (pc, instruction) in instructions.iter().enumerate() {
            let edges = Edges::of(instruction);
            if !matches!(edges, Edges::Next) {
                edges.successors(pc, instructions.len(), |target| {
                    starts[target] = true;
                })?;
                if pc + 1 < instructions.len() {
                    starts[pc + 1] = true;
                }
            }
        }
        let mut pending = List::new();
        pending
            .try_reserve_exact(count)
            .map_err(|_| LlvmLoweringError::unsupported("native control-flow allocation limit"))?;
        pending.push(0);
        reachable[0] = true;
        while let Some(pc) = pending.pop() {
            let Some(instruction) = instructions.get(pc) else {
                continue;
            };
            if let Instruction::NewClosure {
                func_id,
                captures,
                capture_types,
                lexical_types,
                ..
            } = instruction
                && crate::llvm::instruction::native_capture_admission(
                    module, *func_id,
                    capture_types.as_deref(),
                    captures.len(),
                    lexical_types,
                )
                .is_err()
            {
                // The emitter runs this same admission before allocation and
                // terminates the path with its executable refusal. A surrounding
                // TryBegin has already contributed the exceptional successor.
                continue;
            }
            Edges::of(instruction).successors(pc, instructions.len(), |next| {
                entry_is_target |= next == 0;
                if !reachable[next] {
                    reachable[next] = true;
                    pending.push(next);
                }
            })?;
        }
        Ok(Self {
            starts: starts
                .into_iter()
                .enumerate()
                .filter_map(|(pc, start)| (start && reachable[pc]).then_some(pc))
                .collect(),
            reachable,
            entry_is_target,
        })
    }
}

#[cfg(test)]
#[path = "../../tests/llvm/instruction_flow.rs"]
mod tests;

#[cfg(test)]
#[path = "../../tests/llvm/returned_projections.rs"]
mod returned_projections;
