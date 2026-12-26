//! Short read-only regions over the unchanged wire image. Number scalar values
//! (not registers) within a single straight-line entry. A branch to the middle
//! starts with its own PC and its actual inputs, never a predecessor's values.
use super::super::list_storage::DirectList;
use super::{InterpreterState, POLL_MASK, arithmetic, inline_int_i64};
use crate::{
    bytecode::decode_instruction,
    copy_plan::{self, CopyNode},
    instruction::{ExtendedSubOpcode, Instruction as I, Opcode, Reg},
    interpreter::transient,
    module::FunctionId,
    types::{TypeId, TypeRef},
    value::{MAX_SMALL_INT, MIN_SMALL_INT, Value},
};
use verum_common::{List, Maybe};

const STEPS: usize = 32;
const VALUES: usize = 2 * STEPS;
const LISTS: usize = 4;
type Id = u8;

#[derive(Clone, Copy, PartialEq)]
enum ValueDef {
    Input(Reg),
    Literal(i32),
    Arithmetic(Opcode, Id, Id),
    Read(u8, Id),
}

#[derive(Default)]
struct Plan {
    values: List<ValueDef>,
    owners: List<Reg>,
    outputs: List<(Reg, Id)>,
    steps: u8,
    resume: u32,
}

impl Plan {
    fn intern(&mut self, value: ValueDef) -> Maybe<Id> {
        if let Some(index) = self.values.iter().position(|&existing| existing == value) {
            return Some(index as Id);
        }
        if self.values.len() == VALUES {
            return None;
        }
        let index = self.values.len() as Id;
        self.values.push(value);
        Some(index)
    }

    fn current(&self, reg: Reg) -> Maybe<Id> {
        self.outputs
            .iter()
            .find(|(r, _)| *r == reg)
            .map(|&(_, id)| id)
    }

    fn scalar(&mut self, reg: Reg) -> Maybe<Id> {
        if let Some(id) = self.current(reg) {
            return Some(id);
        }
        self.intern(ValueDef::Input(reg))
    }

    fn owner(&mut self, reg: Reg) -> Maybe<u8> {
        if self.current(reg).is_some() {
            return None;
        }
        if let Some(slot) = self.owners.iter().position(|&r| r == reg) {
            return Some(slot as u8);
        }
        if self.owners.len() == LISTS {
            return None;
        }
        let slot = self.owners.len() as u8;
        self.owners.push(reg);
        Some(slot)
    }

    /// Preflight is side-effect free. Even intermediate integers must fit the
    /// immediate representation: boxing one would mutate the global box table.
    fn evaluate(&self, state: &InterpreterState, values: &mut [Value; VALUES]) -> Maybe<()> {
        let mut lists = [const { None }; LISTS];
        for (slot, &reg) in self.owners.iter().enumerate() {
            lists[slot] = Some(DirectList::borrow(state, state.get_reg(reg))?);
        }
        for (i, &value) in self.values.iter().enumerate() {
            values[i] = match value {
                ValueDef::Input(reg) => state.get_reg(reg),
                ValueDef::Literal(v) => Value::from_i64(i64::from(v)),
                ValueDef::Arithmetic(op, a, b) => {
                    let n = arithmetic(
                        op,
                        integer(values[a as usize])?,
                        integer(values[b as usize])?,
                    )?;
                    if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n) {
                        return None;
                    }
                    Value::from_i64(n)
                }
                ValueDef::Read(owner, idx) => {
                    let index = integer(values[idx as usize])?;
                    let value = lists[owner as usize].as_ref()?.get(index)?;
                    if !(value.is_inline_int() || value.is_float()) {
                        return None;
                    }
                    value
                }
            }
        }
        Some(())
    }
}

#[inline]
fn integer(value: Value) -> Maybe<i64> {
    value.is_inline_int().then(|| inline_int_i64(value))
}

#[cold]
fn prepare(code: &[u8], start: usize, slots: u16) -> Maybe<Plan> {
    let mut plan = Plan::default();
    let mut pc = start;
    let mut reads = 0;
    while usize::from(plan.steps) < STEPS && pc < code.len() {
        let op = Opcode::from_byte(code[pc])?;
        match op {
            Opcode::LoadI
            | Opcode::AddI
            | Opcode::SubI
            | Opcode::MulI
            | Opcode::Mov
            | Opcode::GetE => {}
            Opcode::Extended
                if code.get(pc + 1) == Some(&(ExtendedSubOpcode::CloneTyped as u8)) =>
            {
                // Do not invoke the general decoder on nested type operands.
                let mut at = pc + 2;
                crate::encoding::decode_reg(code, &mut at).ok()?;
                crate::encoding::decode_reg(code, &mut at).ok()?;
                if *code.get(at)? != crate::bytecode::CONCRETE_TYPE_TAG {
                    return None;
                }
            }
            _ => break,
        }
        let (dst, id) = match decode_instruction(code, &mut pc).ok()? {
            I::LoadI { dst, value } => {
                (dst, plan.intern(ValueDef::Literal(value.try_into().ok()?))?)
            }
            I::BinaryI { dst, a, b, .. } if a.0 < slots && b.0 < slots => {
                let left = plan.scalar(a)?;
                let right = plan.scalar(b)?;
                (dst, plan.intern(ValueDef::Arithmetic(op, left, right))?)
            }
            I::GetE { dst, arr, idx } if arr.0 < slots && idx.0 < slots => {
                let owner = plan.owner(arr)?;
                let index = plan.scalar(idx)?;
                reads += 1;
                (dst, plan.intern(ValueDef::Read(owner, index))?)
            }
            I::Mov { dst, src } => (dst, plan.current(src)?),
            I::CloneTyped { dst, src, type_ref }
                if matches!(type_ref, TypeRef::Concrete(TypeId::INT | TypeId::FLOAT))
                    && matches!(copy_plan::direct_node(&type_ref), Some(CopyNode::Identity)) =>
            {
                (dst, plan.current(src)?)
            }
            _ => return None,
        };
        // A scalar overwrite changes the register's value number. Never
        // forward a List through a store, a projected slot, or another read.
        if dst.0 >= slots || plan.owners.contains(&dst) {
            return None;
        }
        if let Some((_, old)) = plan.outputs.iter_mut().find(|(r, _)| *r == dst) {
            *old = id;
        } else {
            plan.outputs.push((dst, id));
        }
        plan.steps += 1;
    }
    if reads <= plan.owners.len() {
        return None;
    }
    plan.resume = pc.try_into().ok()?;
    Some(plan)
}

// Keyed by verified image (transient::Sites), function and actual byte PC.
// Collisions decline without repeated analysis or displacing a hot plan.
#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    sites: List<Maybe<(FunctionId, usize, Maybe<Plan>)>>,
}

impl Cache {
    fn find(&mut self, id: FunctionId, code: &[u8], pc: usize, slots: u16) -> Maybe<usize> {
        const N: usize = 64;
        if self.sites.is_empty() {
            self.sites.resize_with(N, || None);
        }
        let slot = ((id.0 as usize).wrapping_mul(31) ^ pc ^ (pc >> 6)) & (N - 1);
        let (key, start, plan) =
            self.sites[slot].get_or_insert_with(|| (id, pc, prepare(code, pc, slots)));
        (*key == id && *start == pc && plan.is_some()).then_some(slot)
    }
}

#[inline]
pub(super) fn run(state: &mut InterpreterState, code: &[u8], pc: usize, prefix: u64) -> bool {
    execute(state, code, pc, prefix).is_some()
}

fn execute(state: &mut InterpreterState, code: &[u8], pc: usize, prefix: u64) -> Maybe<()> {
    let frame = state.call_stack.current()?;
    let id = frame.function;
    if !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || state.config.count_instructions
        || state.config.typed_copy_limits.max_work == 0
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || !transient::verified_entry(state, id)
    {
        return None;
    }
    let f = state.module.get_function(id)?;
    let start = f.bytecode_offset as usize;
    if frame.reg_count != f.register_count
        || !std::ptr::eq(
            code,
            state
                .module
                .bytecode
                .get(start..start.checked_add(f.bytecode_length as usize)?)?,
        )
    {
        return None;
    }
    let base = frame.reg_base;
    let slot = state
        .transient
        .indexed_reads
        .find(id, code, pc, frame.reg_count)?;
    let plan = state.transient.indexed_reads.sites[slot]
        .as_ref()?
        .2
        .as_ref()?;
    // The first opcode was charged in dispatch. No committed operation in the
    // region (including an already completed prefix) can cross a poll or limit.
    let extra = prefix + u64::from(plan.steps) - 1;
    let count = state.global_instruction_count;
    let end = count.checked_add(extra)?;
    if count & POLL_MASK > POLL_MASK - extra
        || (state.config.max_instructions != 0 && end > state.config.max_instructions)
    {
        return None;
    }

    let mut values = [Value::unit(); VALUES];
    plan.evaluate(state, &mut values)?;
    // No live storage borrows or fallible operations remain. In this mode
    // plain register writes have no observer, generation change, or AD hook.
    // Publish every final slot, including scratch registers read by successors.
    for &(dst, value) in &plan.outputs {
        state.registers.set(base, dst, values[value as usize]);
    }
    let resume = plan.resume;
    state.global_instruction_count = end;
    state.set_pc(resume);
    Some(())
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/indexed_reads.rs"]
mod tests;
