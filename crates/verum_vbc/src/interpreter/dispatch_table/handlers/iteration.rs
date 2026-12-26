//! A pure prefix of an already selected body. No value, reference, permission,
//! or caller identity is cached. The next operation (including any dynamic
//! call, write, or overflow check) always executes through ordinary dispatch.
use super::super::{InterpreterState, POLL_MASK};
use super::{cbgr_helpers, scalar_run};
use crate::{
    bytecode::decode_instruction,
    copy_plan::{self, CopyNode},
    instruction::{Instruction as I, Opcode, Reg},
    interpreter::transient,
    module::FunctionId,
    types::{TypeId, TypeRef},
    value::Value,
};
use verum_common::{List, Maybe};

const TAIL: usize = 6;

#[derive(Clone, Copy)]
enum Input {
    Left,
    Right,
    Literal(i32),
}

#[derive(Clone, Copy)]
struct Plan {
    owner: Reg,
    fields: [u32; 2],
    first: [Reg; 3],
    relation: Opcode,
    reverse: bool,
    jump_on: bool,
    branch: u32,
    resume: u32,
    count: u8,
    writes: [(Reg, Input); TAIL],
}

/// Kept inside the image's verified function prefix. Bound space and cold
/// analysis even for images containing many different accessors.
#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    slots: List<Maybe<(FunctionId, Maybe<Plan>)>>,
}

impl Cache {
    fn find(&mut self, id: FunctionId, code: &[u8], slots: u16) -> Maybe<Plan> {
        const N: usize = 64;
        if self.slots.is_empty() {
            self.slots.resize(N, None);
        }
        let slot = &mut self.slots[id.0 as usize % N];
        if let Some((key, plan)) = slot {
            return if *key == id { *plan } else { None };
        }
        let result = prepare(code, slots);
        *slot = Some((id, result));
        result
    }
}

// Compile two same-owner projections, a scalar comparison and a conditional
// branch. On fallthrough, forward only values whose origin is known inside
// this region. Preserve every destination, including repeated assignments.
#[cold]
fn prepare(code: &[u8], slots: u16) -> Maybe<Plan> {
    let mut pc = 0;
    let mut next = |opcode: Opcode| {
        if *code.get(pc)? != opcode as u8 {
            return None;
        }
        decode_instruction(code, &mut pc).ok()
    };
    let I::GetF {
        dst: x,
        obj: owner,
        field_idx: left,
    } = next(Opcode::GetF)?
    else {
        return None;
    };
    let I::GetF {
        dst: y,
        obj,
        field_idx: right,
    } = next(Opcode::GetF)?
    else {
        return None;
    };
    let relation = Opcode::from_byte(*code.get(pc)?)?;
    if !matches!(
        relation,
        Opcode::LtI | Opcode::LeI | Opcode::GtI | Opcode::GeI
    ) {
        return None;
    }
    let I::CmpI {
        dst: flag, a, b, ..
    } = decode_instruction(code, &mut pc).ok()?
    else {
        return None;
    };
    if !matches!(
        Opcode::from_byte(*code.get(pc)?)?,
        Opcode::JmpIf | Opcode::JmpNot
    ) {
        return None;
    }
    let (cond, offset, jump_on) = match decode_instruction(code, &mut pc).ok()? {
        I::JmpIf { cond, offset } => (cond, offset, true),
        I::JmpNot { cond, offset } => (cond, offset, false),
        _ => return None,
    };
    let reverse = match (a, b) {
        pair if pair == (x, y) => false,
        pair if pair == (y, x) => true,
        _ => return None,
    };
    if obj != owner
        || x == y
        || cond != flag
        || owner.0 >= slots
        || [x, y, flag].iter().any(|r| *r == owner || r.0 >= slots)
        || left == right
        || offset <= 0
    {
        return None;
    }
    let target = pc.checked_add(offset as usize)?;
    if target >= code.len() {
        return None;
    }
    let mut result = Plan {
        owner,
        fields: [left, right],
        first: [x, y, flag],
        relation,
        reverse,
        jump_on,
        branch: target.try_into().ok()?,
        resume: pc.try_into().ok()?,
        count: 0,
        writes: [(Reg(0), Input::Left); TAIL],
    };
    for index in 0..TAIL {
        let opcode = Opcode::from_byte(*code.get(pc)?)?;
        if !matches!(opcode, Opcode::GetF | Opcode::Mov | Opcode::LoadI)
            && !(opcode == Opcode::Extended
                && code.get(pc + 1)
                    == Some(&(crate::instruction::ExtendedSubOpcode::CloneTyped as u8)))
        {
            break;
        }
        // Never decode an open or nested type for speculation. Even
        // malformed candidate data must cost only two bounded registers.
        if opcode == Opcode::Extended {
            let mut at = pc + 2;
            crate::encoding::decode_reg(code, &mut at).ok()?;
            crate::encoding::decode_reg(code, &mut at).ok()?;
            if *code.get(at)? != crate::bytecode::CONCRETE_TYPE_TAG {
                return None;
            }
        }
        let previous = |src| {
            result.writes[..index]
                .iter()
                .rev()
                .find(|(reg, _)| *reg == src)
                .map(|(_, input)| *input)
        };
        let (dst, input) = match decode_instruction(code, &mut pc).ok()? {
            I::GetF {
                dst,
                obj,
                field_idx,
            } if obj == owner && field_idx == left => (dst, Input::Left),
            I::GetF {
                dst,
                obj,
                field_idx,
            } if obj == owner && field_idx == right => (dst, Input::Right),
            I::Mov { dst, src } => (dst, previous(src)?),
            I::CloneTyped { dst, src, type_ref }
                if type_ref == TypeRef::Concrete(TypeId::INT)
                    && matches!(copy_plan::direct_node(&type_ref), Some(CopyNode::Identity)) =>
            {
                (dst, previous(src)?)
            }
            I::LoadI { dst, value } => (dst, Input::Literal(value.try_into().ok()?)),
            _ => return None,
        };
        if dst == owner || dst.0 >= slots || pc > target {
            return None;
        }
        result.writes[index] = (dst, input);
        result.count += 1;
        result.resume = pc.try_into().ok()?;
    }
    if result.count == 0 {
        return None;
    }
    Some(result)
}

#[inline]
pub(in super::super) fn run(state: &mut InterpreterState, id: FunctionId) -> bool {
    let Some(f) = state.module.get_function(id) else {
        return false;
    };
    let start = f.bytecode_offset as usize;
    if state.module.bytecode.get(start) != Some(&(Opcode::GetF as u8)) {
        return false;
    }
    execute(state, id).is_some()
}

#[inline(never)]
fn execute(state: &mut InterpreterState, id: FunctionId) -> Maybe<()> {
    let count = state.global_instruction_count;
    // The initial poll and first charge already took place. A conservative
    // guard covers either successor, with no need to undo a partial region.
    const EXTRA: u64 = 3 + TAIL as u64;
    if count & POLL_MASK > POLL_MASK - EXTRA
        || (state.config.max_instructions != 0
            && state.config.max_instructions.saturating_sub(count) < EXTRA)
        || state.config.count_instructions
        || state.config.typed_copy_limits.max_work == 0
        || state.task_may_suspend
        || state.turn_yielded
        // verified_entry also excludes all recording modes where Mov,
        // LoadI, or CloneTyped would update differentiable slot bindings.
        || state.hessian_input.is_some()
        || !transient::verified_entry(state, id)
    {
        return None;
    }
    let f = state.module.get_function(id)?;
    let frame = state.call_stack.current()?;
    // Only a fresh, unrestricted frame has the sentinel. Even if the
    // selected prefix fits, never specialize inside an operand envelope.
    if frame.reg_count != f.register_count || frame.operand_end != u32::MAX || frame.pc != 0 {
        return None;
    }
    let start = f.bytecode_offset as usize;
    let code = state
        .module
        .bytecode
        .get(start..start.checked_add(f.bytecode_length as usize)?)?;
    let plan = state.transient.iterations.find(id, code, frame.reg_count)?;
    let receiver = state.get_reg(plan.owner);
    // Accept a direct pointer or a single live reference to a prior frame.
    // Writes below cannot rebind a receiver or any intermediate referent.
    if !receiver.is_regular_ptr()
        && (!cbgr_helpers::is_cbgr_ref(&receiver)
            || cbgr_helpers::decode_cbgr_ref(receiver).0 >= frame.reg_base)
    {
        return None;
    }
    // direct_record checks the generation and live slot, and rejects a
    // second indirection. The index comparison above grants no read rights.
    let record = super::memory_collections::direct_record(state, receiver)?;
    let left = record.field(plan.fields[0] as usize)?;
    let right = record.field(plan.fields[1] as usize)?;
    let (a, b) = if plan.reverse {
        (right, left)
    } else {
        (left, right)
    };
    let flag = scalar_run::binary(plan.relation, a, b)?;
    // No effects above. From here the only operations are infallible writes
    // to plain slots. No hooks, aliases to the current frame, AD, or raw
    // reads remain. A CloneTyped of a guarded Int costs one work unit.
    state.set_reg(plan.first[0], left);
    state.set_reg(plan.first[1], right);
    state.set_reg(plan.first[2], flag);
    let mut extra = 3;
    let pc = if flag.is_truthy() != plan.jump_on {
        for &(dst, src) in &plan.writes[..usize::from(plan.count)] {
            let value = match src {
                Input::Left => left,
                Input::Right => right,
                Input::Literal(i) => Value::from_i64(i64::from(i)),
            };
            state.set_reg(dst, value);
        }
        extra += u64::from(plan.count);
        plan.resume
    } else {
        plan.branch
    };
    state.global_instruction_count += extra;
    state.set_pc(pc);
    Some(())
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/iteration.rs"]
mod tests;
