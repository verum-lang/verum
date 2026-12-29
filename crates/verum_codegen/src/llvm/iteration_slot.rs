//! T6652. A VBC register can share a native spill with other values.
//! Require the actual cell to stay private and prove absence of reads of
//! its old word after either transfer. This does not authorize a release.
use super::{branches, operand};
use verum_common::{List, Map, Maybe, Set, layout::VALUE_SLOT_SIZE};
use verum_llvm::{
    AddressSpace, AtomicOrdering,
    attributes::{Attribute, AttributeLoc},
    basic_block::BasicBlock,
    types::BasicTypeEnum,
    values::{
        AnyValueEnum, BasicValue, BasicValueEnum, CallSiteValue, InstructionOpcode as Op,
        InstructionValue, PointerValue,
    },
};

struct Budget<'a> {
    total: &'a mut usize,
    local: usize,
}

impl Budget<'_> {
    fn spend(&mut self, amount: usize) -> Maybe<()> {
        *self.total = self.total.checked_sub(amount)?;
        self.local = self.local.checked_sub(amount)?;
        Some(())
    }
}

fn word(ty: BasicTypeEnum<'_>) -> bool {
    let bits = match ty {
        BasicTypeEnum::IntType(t) => t.get_bit_width(),
        BasicTypeEnum::FloatType(t) => t.get_bit_width(),
        _ => return false,
    };
    u64::from(bits) == VALUE_SLOT_SIZE * 8
}

pub(super) fn instruction(value: AnyValueEnum<'_>) -> Maybe<InstructionValue<'_>> {
    match value {
        AnyValueEnum::InstructionValue(i) => Some(i),
        value => BasicValueEnum::try_from(value).ok()?.as_instruction_value(),
    }
}

// One immutable graph per selected caller. The re-entry index is the
// instruction immediately following a call that can return twice.
pub(in crate::llvm) struct Flow<'ctx> {
    entry: BasicBlock<'ctx>,
    order: Map<InstructionValue<'ctx>, usize>,
    successors: Map<BasicBlock<'ctx>, List<BasicBlock<'ctx>>>,
    reentry: List<(BasicBlock<'ctx>, usize)>,
}

impl<'ctx> Flow<'ctx> {
    pub(in crate::llvm) fn index(
        blocks: &[BasicBlock<'ctx>],
        expected_reentries: usize,
        total: &mut usize,
    ) -> Maybe<Self> {
        let mut budget = Budget {
            total,
            local: 65_536,
        };
        budget.spend(blocks.len())?;
        let entry = *blocks.first()?;
        let function = entry.get_parent()?;
        let twice = Attribute::get_named_enum_kind_id("returns_twice");
        if twice == 0
            || function.get_first_basic_block()? != entry
            || function.count_basic_blocks() as usize != blocks.len()
        {
            return None;
        }
        let mut order = Map::new();
        let mut successors = Map::new();
        let mut reentry = List::new();
        for &block in blocks {
            if block.get_parent()? != function {
                return None;
            }
            let last = block.get_terminator()?;
            for (at, op) in block.get_instructions().enumerate() {
                budget.spend(1)?;
                match op.get_opcode() {
                    Op::Load | Op::Store | Op::Alloca => {
                        order.insert(op, at);
                    }
                    Op::Call => {
                        let call = CallSiteValue::try_from(op).ok()?;
                        // An indirect call or inline assembly lacks a checked
                        // callee here. Do not infer control flow from its name.
                        let callee = call.get_called_fn_value()?;
                        if call
                            .get_enum_attribute(AttributeLoc::Function, twice)
                            .is_some()
                            || callee
                                .get_enum_attribute(AttributeLoc::Function, twice)
                                .is_some()
                        {
                            op.get_next_instruction()?;
                            reentry.push((block, at + 1));
                        }
                    }
                    _ => {}
                }
            }
            let n = last.get_num_operands();
            budget.spend(n as usize)?;
            let mut out = List::new();
            match last.get_opcode() {
                Op::Return | Op::Unreachable => {}
                Op::UncondBr if n == 1 => out.push(last.get_operand(0)?.block()?),
                Op::CondBr if n == 3 => {
                    let (yes, no) = branches(block)?;
                    out.push(yes);
                    out.push(no);
                }
                Op::Switch if n >= 2 => {
                    // LLVM 23 stores the case constants separately. Every
                    // operand after the condition is a successor, starting
                    // with the default. Require a block at each position.
                    for i in 1..n {
                        out.push(last.get_operand(i)?.block()?);
                    }
                }
                _ => return None,
            }
            if out.iter().any(|b| b.get_parent() != Some(function))
                || successors.insert(block, out).is_some()
            {
                return None;
            }
        }
        if reentry.len() != expected_reentries {
            return None;
        }
        Some(Self {
            entry,
            order,
            successors,
            reentry,
        })
    }

    /// Both continuations and every non-local re-entry start with the
    /// old value live. A full ordinary store kills that value on its path.
    pub(in crate::llvm) fn unread(
        &self,
        slot: InstructionValue<'ctx>,
        branch: InstructionValue<'ctx>,
        transfer: InstructionValue<'ctx>,
        total: &mut usize,
    ) -> Maybe<()> {
        let mut budget = Budget {
            total,
            local: 16_384,
        };
        budget.spend(1)?;
        if slot.get_opcode() != Op::Alloca
            || slot.get_parent()? != self.entry
            || !self.order.contains_key(&slot)
            || !word(slot.get_allocated_type().ok()?)
            || PointerValue::try_from(slot)
                .ok()?
                .get_type()
                .get_address_space()
                != AddressSpace::default()
            || slot.get_num_operands() != 1
            || branch.get_parent()?.get_terminator()? != branch
            || !self.successors.contains_key(&branch.get_parent()?)
            || transfer.get_opcode() != Op::Store
        {
            return None;
        }
        let BasicValueEnum::IntValue(count) = slot.get_operand(0)?.value()? else {
            return None;
        };
        if count.get_type().get_bit_width() > 64 || count.get_zero_extended_constant()? != 1 {
            return None;
        }
        let (empty, present) = branches(branch.get_parent()?)?;
        let merged = transfer.get_parent()?;
        let item = operand(transfer, 1)?;
        if empty == present
            || empty == merged
            || item == slot
            || item.get_opcode() != Op::Alloca
            || item.get_parent()? != self.entry
            || !word(item.get_allocated_type().ok()?)
            || !word(transfer.get_operand(0)?.value()?.get_type())
            || transfer.get_volatile().ok()?
            || transfer.get_atomic_ordering().ok()? != AtomicOrdering::NotAtomic
        {
            return None;
        }
        let after = self.order.get(&transfer)?.checked_add(1)?;
        transfer.get_next_instruction()?;

        // Index only this alloca's uses. LLVM use-list order is unrelated
        // to instruction order, so never take its first member as a kill.
        let mut accesses: Map<BasicBlock<'ctx>, List<(usize, Op)>> = Map::new();
        let mut next = Some(slot.get_first_use()?);
        while let Some(usage) = next {
            budget.spend(1)?;
            let user = instruction(usage.get_user())?;
            let ty = match user.get_opcode() {
                Op::Load if operand(user, 0)? == slot => {
                    BasicTypeEnum::try_from(user.get_type()).ok()?
                }
                Op::Store if operand(user, 1)? == slot => user.get_operand(0)?.value()?.get_type(),
                _ => return None,
            };
            if !word(ty)
                || user.get_volatile().ok()?
                || user.get_atomic_ordering().ok()? != AtomicOrdering::NotAtomic
            {
                return None;
            }
            accesses
                .entry(user.get_parent()?)
                .or_default()
                .push((*self.order.get(&user)?, user.get_opcode()));
            next = usage.get_next_use();
        }
        budget.spend(self.reentry.len() + 2)?;
        let mut pending = self.reentry.clone();
        pending.push((empty, 0));
        pending.push((merged, after));
        let mut seen = Set::new();
        while let Some((block, start)) = pending.pop() {
            budget.spend(1)?;
            // A back edge to the transfer block must also check its prefix.
            if start == 0 && !seen.insert(block) {
                continue;
            }
            if let Some(uses) = accesses.get(&block) {
                budget.spend(uses.len())?;
                if let Some((_, first)) = uses
                    .iter()
                    .filter(|(n, _)| *n >= start)
                    .min_by_key(|(n, _)| *n)
                {
                    if *first == Op::Load {
                        return None;
                    }
                    continue;
                }
            }
            let edges = self.successors.get(&block)?;
            budget.spend(edges.len())?;
            for &to in edges {
                pending.push((to, 0));
            }
        }
        Some(())
    }
}
