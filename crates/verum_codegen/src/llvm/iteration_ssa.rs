//! T6652. Check the closed physical consumer before inspecting the future
//! of its spill. Each use list is inspected at most one past its expected
//! length. The only optional gap is a separate load/add/store counter tick.
use super::{branches, integer, iteration_slot::instruction, operand};
use verum_common::{
    Maybe,
    layout::{VARIANT_PAYLOAD_OFFSET, VARIANT_TAG_OFFSET},
    well_known_types::maybe_none_tag,
};
use verum_llvm::{
    AddressSpace, AtomicOrdering, IntPredicate,
    basic_block::BasicBlock,
    module::{Linkage, Module},
    types::BasicTypeEnum,
    values::{
        BasicValue, BasicValueEnum, InstructionOpcode as Op, InstructionValue as Inst, PhiValue,
        PointerValue,
    },
};

pub(super) fn only_user(value: Inst<'_>) -> Maybe<Inst<'_>> {
    let usage = value.get_first_use()?;
    if usage.get_next_use().is_some() {
        return None;
    }
    instruction(usage.get_user())
}

fn two_users(value: Inst<'_>, a: Inst<'_>, b: Inst<'_>) -> Maybe<()> {
    let first = value.get_first_use()?;
    let second = first.get_next_use()?;
    if a == b || second.get_next_use().is_some() {
        return None;
    }
    let pair = (
        instruction(first.get_user())?,
        instruction(second.get_user())?,
    );
    (pair == (a, b) || pair == (b, a)).then_some(())
}

pub(super) fn plain(op: Inst<'_>) -> Maybe<()> {
    (matches!(op.get_opcode(), Op::Load | Op::Store)
        && !op.get_volatile().ok()?
        && op.get_atomic_ordering().ok()? == AtomicOrdering::NotAtomic)
        .then_some(())
}

// The offset is a byte displacement, not the first index of an arbitrary
// aggregate. Inbounds alone does not establish the address of a field.
pub(super) fn byte_gep(gep: Inst<'_>, base: Inst<'_>, offset: u64) -> Maybe<()> {
    if gep.get_opcode() != Op::GetElementPtr
        || gep.get_num_operands() != 2
        || !gep.get_in_bounds_flag().ok()?
        || operand(gep, 0)? != base
        || PointerValue::try_from(base)
            .ok()?
            .get_type()
            .get_address_space()
            != AddressSpace::default()
        || integer(gep, 1, 64)? != offset
    {
        return None;
    }
    let BasicTypeEnum::IntType(t) = gep.get_gep_source_element_type().ok()? else {
        return None;
    };
    (t.get_bit_width() == 8).then_some(())
}

// No additional incoming control edges, including a second edge from
// the same terminator. Phi incoming labels are not LLVM uses of a block.
fn entered(block: BasicBlock<'_>, from: Inst<'_>) -> Maybe<()> {
    let usage = block.get_first_use()?;
    (usage.get_next_use().is_none() && instruction(usage.get_user())? == from).then_some(())
}

fn following<'ctx>(op: Inst<'ctx>, kind: Op) -> Maybe<Inst<'ctx>> {
    let next = op.get_next_instruction()?;
    (next.get_opcode() == kind).then_some(next)
}

fn adjacent_user<'ctx>(op: Inst<'ctx>, kind: Op) -> Maybe<Inst<'ctx>> {
    let next = following(op, kind)?;
    (only_user(op)? == next && operand(next, 0)? == op).then_some(next)
}

// Permit a counter tick on constant storage only. No pointer derived from a
// local spill is a constant. A name is not evidence of disjoint storage.
fn before<'ctx>(module: &Module<'ctx>, mut next: Inst<'ctx>, expected: Inst<'ctx>) -> Maybe<()> {
    if next != expected {
        if next.get_opcode() != Op::Load {
            return None;
        }
        let BasicValueEnum::PointerValue(counter) = next.get_operand(0)?.value()? else {
            return None;
        };
        plain(next)?;
        let add = adjacent_user(next, Op::Add)?;
        let store = adjacent_user(add, Op::Store)?;
        plain(store)?;
        if !counter.is_const() || counter.get_name().to_bytes().len() > 128 {
            return None;
        }
        let global = module.get_global(counter.get_name().to_str().ok()?)?;
        if global.as_pointer_value() != counter
            || !global.is_thread_local()
            || global.get_linkage() != Linkage::Internal
            || integer(add, 1, 64)? != 1
            || store.get_operand(1)?.value()? != BasicValueEnum::PointerValue(counter)
        {
            return None;
        }
        next = store.get_next_instruction()?;
    }
    (next == expected).then_some(())
}

fn to<'ctx>(block: BasicBlock<'ctx>, target: BasicBlock<'ctx>) -> Maybe<Inst<'ctx>> {
    let br = block.get_terminator()?;
    (br.get_opcode() == Op::UncondBr && br.get_operand(0)?.block()? == target).then_some(br)
}

fn field<'ctx>(
    word: Inst<'ctx>,
    slot: Inst<'ctx>,
    offset: u64,
) -> Maybe<(BasicBlock<'ctx>, Inst<'ctx>)> {
    if word.get_opcode() != Op::Add || integer(word, 1, 64)? != 0 {
        return None;
    }
    let load = operand(word, 0)?;
    plain(load)?;
    if load.get_opcode() != Op::Load
        || operand(load, 0)? != slot
        || adjacent_user(load, Op::Add)? != word
    {
        return None;
    }
    let ptr = adjacent_user(word, Op::IntToPtr)?;
    let cmp = following(ptr, Op::ICmp)?;
    if cmp.get_icmp_predicate()? != IntPredicate::EQ
        || operand(cmp, 0)? != ptr
        || !matches!(cmp.get_operand(1)?.value()?, BasicValueEnum::PointerValue(p) if p.is_null())
    {
        return None;
    }
    let guard = adjacent_user(cmp, Op::CondBr)?;
    let (null, live) = branches(guard.get_parent()?)?;
    entered(live, guard)?;
    let gep = live.get_first_instruction()?;
    byte_gep(gep, ptr, offset)?;
    two_users(ptr, cmp, gep)?;
    let read = adjacent_user(gep, Op::Load)?;
    plain(read)?;
    Some((null, read))
}

fn merge<'ctx>(
    block: BasicBlock<'ctx>,
    empty: BasicBlock<'ctx>,
    fallback: u64,
    live: Inst<'ctx>,
) -> Maybe<Inst<'ctx>> {
    let op = block.get_first_instruction()?;
    let phi = PhiValue::try_from(op).ok()?;
    if phi.count_incoming() != 2 || only_user(live)? != op {
        return None;
    }
    let (other, _) = phi.get_incomings().find(|(_, b)| *b == empty)?;
    let BasicValueEnum::IntValue(other) = other else {
        return None;
    };
    if other.get_type().get_bit_width() != 64
        || other.get_zero_extended_constant()? != fallback
        || live.get_next_instruction()? != to(live.get_parent()?, block)?
        || !phi
            .get_incomings()
            .any(|(v, b)| Some(b) == live.get_parent() && v.as_instruction_value() == Some(live))
    {
        return None;
    }
    let store = adjacent_user(op, Op::Store)?;
    plain(store)?;
    Some(store)
}

// Call adaptation, VBC sites and target word size are checked separately.
// Verify the physical data and control paths even in diagnostic-only builds.
pub(in crate::llvm) fn closed<'ctx>(
    module: &Module<'ctx>,
    raw: Inst<'ctx>,
    result: Inst<'ctx>,
    test: Inst<'ctx>,
    payload: Inst<'ctx>,
    branch: Inst<'ctx>,
) -> Maybe<(Inst<'ctx>, Inst<'ctx>)> {
    if raw.get_opcode() != Op::Call
        || (raw != result && adjacent_user(raw, Op::PtrToInt)? != result)
    {
        return None;
    }
    let save = adjacent_user(result, Op::Store)?;
    plain(save)?;
    let slot = operand(save, 1)?;
    if slot.get_opcode() != Op::Alloca {
        return None;
    }
    before(module, save.get_next_instruction()?, operand(test, 0)?)?;
    let (null, tag) = field(test, slot, VARIANT_TAG_OFFSET)?;
    let checked = branch.get_parent()?;
    entered(null, test.get_parent()?.get_terminator()?)?;
    if null.get_first_instruction()? != to(null, checked)? {
        return None;
    }
    let cmp = adjacent_user(tag, Op::ICmp)?;
    if cmp.get_icmp_predicate()? != IntPredicate::EQ
        || integer(cmp, 1, 32)? != u64::from(maybe_none_tag())
    {
        return None;
    }
    let flag = merge(checked, null, 1, adjacent_user(cmp, Op::ZExt)?)?;
    let flag_slot = operand(flag, 1)?;
    if flag_slot == slot
        || flag_slot.get_opcode() != Op::Alloca
        || branch.get_opcode() != Op::CondBr
        || checked.get_terminator()? != branch
    {
        return None;
    }
    let cond = operand(branch, 0)?;
    if cond.get_icmp_predicate()? != IntPredicate::NE
        || integer(cond, 1, 64)? != 0
        || adjacent_user(cond, Op::CondBr)? != branch
    {
        return None;
    }
    let pred = operand(cond, 0)?;
    plain(pred)?;
    if pred.get_opcode() != Op::Load
        || operand(pred, 0)? != flag_slot
        || adjacent_user(pred, Op::ICmp)? != cond
    {
        return None;
    }
    before(module, flag.get_next_instruction()?, pred)?;

    let (empty, present) = branches(checked)?;
    entered(present, branch)?;
    before(
        module,
        present.get_first_instruction()?,
        operand(payload, 0)?,
    )?;
    let (merged, data) = field(payload, slot, VARIANT_PAYLOAD_OFFSET)?;
    let transfer = merge(merged, present, 0, data)?;
    if operand(transfer, 1)? == slot || transfer.get_next_instruction().is_none() {
        return None;
    }
    let roles = [
        raw.get_parent()?,
        null,
        tag.get_parent()?,
        checked,
        empty,
        present,
        data.get_parent()?,
        merged,
    ];
    if roles
        .iter()
        .enumerate()
        .any(|(i, b)| roles[..i].contains(b))
    {
        return None;
    }
    Some((slot, transfer))
}
