//! Lower a checked record step in its already selected frame. Each move
//! forwards a version. A store or constructor publishes an exact PC.
//! Once a store commits, no exit can repeat the write.
use super::super::{DispatchResult, InterpreterState, POLL_MASK};
use super::{cbgr_helpers, extended, memory_collections, scalar_run};
use crate::{
    bytecode::decode_instruction,
    copy_plan::{self, CopyNode},
    instruction::{ExtendedSubOpcode, Instruction as I, Opcode, Reg},
    interpreter::{error::InterpreterResult, transient},
    module::FunctionId,
    types::{TypeId, TypeRef},
    value::Value,
};
use verum_common::{List, Maybe};

mod cycle;
pub(super) use cycle::Backedge;
pub(in super::super) use cycle::run_selected;

const TAIL: usize = 6;
const EXTRA: u64 = 3 + TAIL as u64 + 3;

#[cfg(test)]
fn run(state: &mut InterpreterState, id: FunctionId) -> Maybe<Step> {
    run_selected(state, id).expect("valid parameter convention")
}

#[derive(Clone, Copy)]
enum Input {
    Left,
    Right,
    Predicate,
    Literal(i32),
    Computed,
}

#[derive(Clone, Copy)]
struct Compute {
    op: Opcode,
    dst: Reg,
    a: Input,
    b: Input,
}

#[derive(Clone, Copy)]
struct Constructor {
    dst: Reg,
    type_id: TypeId,
    tag: u32,
    fields: u32,
    end: u32,
}

#[derive(Clone, Copy)]
struct Store {
    compute: Maybe<Compute>,
    site: u32,
    field: u32,
    src: Reg,
    end: u32,
    result: Maybe<Constructor>,
}

/// The other arm can read a flag from the receiver, propagate that single
/// version and branch on it before constructing an empty result. Compile
/// each truth value independently. An effect on either path ends that proof.
struct FlagExit {
    field: u32,
    paths: [Maybe<ExitPath>; 2],
}

#[derive(Clone, Copy)]
struct ExitPath {
    writes: [Reg; TAIL],
    live: u8,
    steps: u8,
    site: u32,
    result: Constructor,
}

// Only producer-local bytecode facts. The caller, permission to fold and
// actual values must be checked afresh on every invocation.
struct ReturnWrites {
    surviving: u8,
    payload: Maybe<(Reg, Input)>,
}

struct Plan {
    // Scheduling hint only. The checked call and projection are relinked
    // from the active image at every entry, including this first turn.
    backedge: Maybe<cycle::Backedge>,
    owner: Reg,
    fields: [u32; 2],
    first: [Reg; 3],
    relation: Opcode,
    reverse: bool,
    jump_on: bool,
    branch: u32,
    resume: u32,
    count: u8,
    live: u8,
    writes: [(Reg, Input); TAIL + 4],
    returning: Maybe<ReturnWrites>,
    store: Maybe<Store>,
    exit: Maybe<FlagExit>,
}

impl Plan {
    fn version(&self, src: Reg) -> Maybe<Input> {
        self.writes[..self.live as usize]
            .iter()
            .find(|(dst, _)| *dst == src)
            .map(|(_, input)| *input)
    }

    // Before the first effect, private slots have no observer. A later
    // write replaces the slot binding, but aliases keep their old version.
    fn bind(&mut self, dst: Reg, value: Input) {
        if let Some(slot) = self.writes[..self.live as usize]
            .iter_mut()
            .find(|(r, _)| *r == dst)
        {
            slot.1 = value;
        } else {
            self.writes[self.live as usize] = (dst, value);
            self.live += 1;
        }
    }

    // A committed return proves exactly which definitions will be replaced
    // before the frame leaves. Keep the full set for every other exit.
    #[cold]
    fn compose(&mut self, dst: Reg, window: &transient::Committed) -> u8 {
        let copies = &window.copies[..usize::from(window.count)];
        let payload = window.retirement.and_then(|r| Some((r, self.version(r)?)));
        let mut surviving = 0;
        for i in 0..usize::from(self.live) {
            let reg = self.writes[i].0;
            if reg != dst && Some(reg) != window.retirement && !copies.contains(&reg) {
                self.writes.swap(surviving, i);
                surviving += 1;
            }
        }
        self.returning = Some(ReturnWrites {
            surviving: surviving as u8,
            payload,
        });
        surviving as u8
    }

    #[inline]
    fn payload(&self, reg: Reg) -> Maybe<Input> {
        if let Some((source, input)) = self.returning.as_ref().and_then(|r| r.payload)
            && source == reg
        {
            return Some(input);
        }
        self.version(reg)
    }
}

type Step = (usize, Opcode, InterpreterResult<DispatchResult>);

// The sole lowering at this verified New PC accepts a closed constructor:
// only immediate operands and their local copies can reach its fields.
// Bind the schedule to both producer sites and their actual input bits.
#[derive(Clone, Copy, Eq, PartialEq, Hash)]
struct Cleanup {
    caller: FunctionId,
    after_new: u32,
    transfer: FunctionId,
    producer: FunctionId,
    payload: Reg,
    productive_end: u32,
    terminal_site: u32,
    inputs: [u64; 2],
    header: u32,
    landing: u32,
    after_test: u32,
    receiver: Reg,
    condition: Reg,
}

// Only inline integer literals and the producer's final Boolean. Never
// retain a register version, an owner address, a borrow or an admission.
struct Schedule {
    items: List<Value>,
    inputs: [Value; 2],
    flag: Value,
    resume: u32,
}

/// Kept inside the image's verified function prefix. Bound space and cold
/// analysis even for images containing many different accessors.
#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    slots: List<Maybe<(FunctionId, Maybe<Box<Plan>>)>>,
    cleanups: transient::ProofSlots<Cleanup, Schedule, 64>,
}

impl Cache {
    const SLOTS: usize = 64;

    // From selection to publication there is no call, image swap or
    // reentry. The checked scalar store can only mutate the receiver.
    #[inline]
    fn selected(&self, index: usize) -> &Plan {
        self.slots[index]
            .as_ref()
            .and_then(|(_, p)| p.as_deref())
            .expect("selected record step")
    }

    #[inline]
    fn selected_mut(&mut self, index: usize) -> &mut Plan {
        self.slots[index]
            .as_mut()
            .and_then(|(_, p)| p.as_deref_mut())
            .expect("selected record step")
    }

    fn find(&mut self, id: FunctionId, code: &[u8], slots: u16) -> Maybe<(usize, Reg)> {
        if self.slots.is_empty() {
            self.slots.resize_with(Self::SLOTS, || None);
        }
        let index = id.0 as usize % Self::SLOTS;
        let slot = &mut self.slots[index];
        let (key, plan) = slot.get_or_insert_with(|| (id, prepare(code, slots).map(Box::new)));
        if *key == id {
            Some((index, plan.as_ref()?.owner))
        } else {
            None
        }
    }
}

// Compile two same-owner projections, a scalar comparison and a conditional
// branch. On fallthrough, forward only values whose origin is known inside
// this region. Preserve the last version at every destination.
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
        backedge: None,
        owner,
        fields: [left, right],
        first: [x, y, flag],
        relation,
        reverse,
        jump_on,
        branch: target.try_into().ok()?,
        resume: pc.try_into().ok()?,
        count: 0,
        live: 0,
        writes: [(Reg(0), Input::Left); TAIL + 4],
        returning: None,
        store: None,
        exit: flag_exit(code, target, owner, slots),
    };
    result.bind(x, Input::Left);
    result.bind(y, Input::Right);
    result.bind(flag, Input::Predicate);
    for _ in 0..TAIL {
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
            I::Mov { dst, src } => (dst, result.version(src)?),
            I::CloneTyped { dst, src, type_ref }
                if type_ref == TypeRef::Concrete(TypeId::INT)
                    && matches!(copy_plan::direct_node(&type_ref), Some(CopyNode::Identity)) =>
            {
                let input = result.version(src)?;
                if matches!(input, Input::Predicate) {
                    return None;
                }
                (dst, input)
            }
            I::LoadI { dst, value } => (dst, Input::Literal(value.try_into().ok()?)),
            _ => return None,
        };
        if dst == owner || dst.0 >= slots || pc > target {
            return None;
        }
        result.bind(dst, input);
        result.count += 1;
        result.resume = pc.try_into().ok()?;
    }
    result.store = store(&result, code.get(..target)?, slots);
    if let Some(c) = result.store.and_then(|s| s.compute) {
        result.bind(c.dst, Input::Computed);
    }
    (result.count != 0 || result.store.is_some()).then_some(result)
}

#[cold]
fn flag_exit(code: &[u8], mut pc: usize, owner: Reg, slots: u16) -> Maybe<FlagExit> {
    if *code.get(pc)? != Opcode::GetF as u8 {
        return None;
    }
    let I::GetF {
        dst,
        obj,
        field_idx,
    } = decode_instruction(code, &mut pc).ok()?
    else {
        return None;
    };
    if obj != owner || dst == owner || dst.0 >= slots {
        return None;
    }
    let path = |flag: bool| {
        let mut at = pc;
        let mut writes = [dst; TAIL];
        let mut live = 1;
        // Count the field read, then at most TAIL - 1 moves or branches.
        // The existing preflight budget also covers the final constructor.
        for steps in 1..=TAIL {
            let op = Opcode::from_byte(*code.get(at)?)?;
            if op == Opcode::Extended {
                let result = constructor(code, at, slots)?;
                return (result.fields == 0).then_some(ExitPath {
                    writes,
                    live: live as u8,
                    steps: (steps + 1) as u8,
                    site: at.try_into().ok()?,
                    result,
                });
            }
            if steps == TAIL || !matches!(op, Opcode::Mov | Opcode::JmpIf | Opcode::JmpNot) {
                return None;
            }
            match decode_instruction(code, &mut at).ok()? {
                I::Mov { dst, src }
                    if dst != owner && dst.0 < slots && writes[..live].contains(&src) =>
                {
                    writes[live] = dst;
                    live += 1;
                }
                I::JmpIf { cond, offset } | I::JmpNot { cond, offset }
                    if offset >= 0 && writes[..live].contains(&cond) =>
                {
                    if flag == (op == Opcode::JmpIf) {
                        at = at.checked_add(offset as usize)?;
                    }
                }
                _ => return None,
            }
        }
        None
    };
    let paths = [path(false), path(true)];
    paths.iter().any(Option::is_some).then_some(FlagExit {
        field: field_idx,
        paths,
    })
}

#[cold]
fn store(plan: &Plan, code: &[u8], slots: u16) -> Maybe<Store> {
    let mut pc = plan.resume as usize;
    let op = Opcode::from_byte(*code.get(pc)?)?;
    let compute = if matches!(op, Opcode::AddI | Opcode::SubI | Opcode::MulI) {
        let I::BinaryI { dst, a, b, .. } = decode_instruction(code, &mut pc).ok()? else {
            return None;
        };
        let (a, b) = (plan.version(a)?, plan.version(b)?);
        if dst == plan.owner
            || dst.0 >= slots
            || matches!(a, Input::Predicate)
            || matches!(b, Input::Predicate)
        {
            return None;
        }
        Some(Compute { op, dst, a, b })
    } else {
        None
    };
    let site = u32::try_from(pc).ok()?;
    if *code.get(pc)? != Opcode::SetF as u8 {
        return None;
    }
    let I::SetF {
        obj,
        field_idx,
        value,
    } = decode_instruction(code, &mut pc).ok()?
    else {
        return None;
    };
    if obj != plan.owner || (compute.map(|c| c.dst) != Some(value) && plan.version(value).is_none())
    {
        return None;
    }
    Some(Store {
        compute,
        site,
        field: field_idx,
        src: value,
        end: pc.try_into().ok()?,
        result: constructor(code, pc, slots),
    })
}

#[cold]
fn constructor(code: &[u8], mut pc: usize, slots: u16) -> Maybe<Constructor> {
    if *code.get(pc)? != Opcode::Extended as u8
        || *code.get(pc + 1)? != ExtendedSubOpcode::MakeVariantTyped as u8
    {
        return None;
    }
    let I::MakeVariantTyped {
        dst,
        type_id,
        tag,
        field_count,
    } = decode_instruction(code, &mut pc).ok()?
    else {
        return None;
    };
    if dst.0 >= slots {
        return None;
    }
    Some(Constructor {
        dst,
        type_id: TypeId(type_id),
        tag,
        fields: field_count,
        end: pc.try_into().ok()?,
    })
}

#[inline]
fn select(state: &mut InterpreterState, id: FunctionId) -> Maybe<(usize, Reg)> {
    let f = state.module.get_function(id)?;
    let start = f.bytecode_offset as usize;
    if state.module.bytecode.get(start) != Some(&(Opcode::GetF as u8)) {
        return None;
    }
    prepare_entry(state, id)
}

#[inline]
fn eligible(state: &InterpreterState, id: FunctionId) -> bool {
    !state.config.count_instructions
        && !state.config.trace_enabled
        && state.config.typed_copy_limits.max_work != 0
        && !state.task_may_suspend
        && !state.turn_yielded
        && !state.transient.observes_branch()
        // verified_entry also excludes all recording modes where Mov,
        // LoadI, or CloneTyped would update differentiable slot bindings.
        && state.hessian_input.is_none()
        && transient::verified_entry(state, id)
}

#[inline(never)]
fn prepare_entry(state: &mut InterpreterState, id: FunctionId) -> Maybe<(usize, Reg)> {
    let count = state.global_instruction_count;
    // The initial poll and first charge already took place. A conservative
    // guard covers either successor, with no need to undo a partial region.
    if count & POLL_MASK > POLL_MASK - EXTRA
        || (state.config.max_instructions != 0
            && state.config.max_instructions.saturating_sub(count) < EXTRA)
        || !eligible(state, id)
    {
        return None;
    }
    let f = state.module.get_function(id)?;
    let frame = state.call_stack.current()?;
    // Only a fresh, unrestricted frame has the sentinel. Even if the
    // selected prefix fits, never specialize inside an operand envelope.
    if frame.function != id
        || !frame.parameter_convention_checked
        || frame.reg_count != f.register_count
        || frame.operand_end != u32::MAX
        || frame.pc != 0
    {
        return None;
    }
    let start = f.bytecode_offset as usize;
    let code = state
        .module
        .bytecode
        .get(start..start.checked_add(f.bytecode_length as usize)?)?;
    state.transient.iterations.find(id, code, frame.reg_count)
}

/// Called only in a freshly validated frame, for a plan owned by the
/// currently admitted image. Even a repeated invocation must obtain its
/// own receiver, generation, write permission and return receipt.
#[inline]
fn execute_selected(state: &mut InterpreterState, index: usize, owner: Reg) -> Maybe<Step> {
    let base = state.reg_base();
    let receiver = state.get_reg(owner);
    // Accept a direct pointer or a single live reference to a prior frame.
    // Writes below cannot rebind a receiver or any intermediate referent.
    if !receiver.is_regular_ptr()
        && (!cbgr_helpers::is_cbgr_ref(&receiver)
            || cbgr_helpers::decode_cbgr_ref(receiver).0 >= base)
    {
        return None;
    }
    // Copy only bytecode facts before borrowing the VM exclusively. The
    // borrow checks the generation and live slot and rejects a second hop.
    let plan = state.transient.iterations.selected(index);
    let exit_field = plan.exit.as_ref().map(|exit| exit.field);
    let Plan {
        fields,
        relation,
        reverse,
        jump_on,
        store: update,
        ..
    } = *plan;
    let record = memory_collections::RecordUpdate::borrow(state, receiver)?;
    let left = record.field(fields[0] as usize)?;
    let right = record.field(fields[1] as usize)?;
    let (a, b) = if reverse {
        (right, left)
    } else {
        (left, right)
    };
    let flag = scalar_run::binary(relation, a, b)?;
    let resume = (0, Opcode::GetF, Ok(DispatchResult::Continue));
    if flag.is_truthy() == jump_on {
        let test = exit_field.and_then(|i| record.field(i as usize));
        let plan = state.transient.iterations.selected(index);
        for (dst, value) in plan.first.into_iter().zip([left, right, flag]) {
            state.registers.set(base, dst, value);
        }
        state.global_instruction_count += 3;
        if let Some(value) = test.filter(|v| v.is_bool())
            && let Some(exit) = &plan.exit
            && let Some(path) = &exit.paths[usize::from(value.is_truthy())]
        {
            for &dst in &path.writes[..usize::from(path.live)] {
                state.registers.set(base, dst, value);
            }
            let site = path.site as usize;
            let sum = path.result;
            state.global_instruction_count += u64::from(path.steps);
            state.set_pc(sum.end);
            let result =
                extended::make_variant_typed(state, sum.dst, sum.type_id, sum.tag, sum.fields);
            return Some((site, Opcode::Extended, result));
        }
        state.call_stack.set_pc(plan.branch);
        return Some(resume);
    }
    let read = |src, computed| match src {
        Input::Left => left,
        Input::Right => right,
        Input::Predicate => flag,
        Input::Literal(i) => Value::from_i64(i64::from(i)),
        Input::Computed => computed,
    };
    // Evaluate the final arithmetic version only after admission. A wide
    // result must be boxed exactly once, even if its slot is overwritten.
    let compute = update.and_then(|store| store.compute);
    let binary = match compute {
        Some(c) => scalar_run::binary(c.op, read(c.a, Value::unit()), read(c.b, Value::unit()))?,
        None => Value::unit(),
    };
    // SetF is the first possible effect on the VM. Only the arithmetic
    // result is forwarded here. The receiver has stayed borrowed since
    // GetF and WRITE is checked now. No speculative exits past this point.
    let direct = update.is_some_and(|store| {
        compute.is_some_and(|c| c.dst == store.src)
            && record.try_store_scalar(store.field as usize, binary)
    });
    let value = |src| read(src, binary);
    let publish = |registers: &mut crate::interpreter::RegisterFile, plan: &Plan, live: u8| {
        for &(dst, src) in &plan.writes[..usize::from(live)] {
            registers.set(base, dst, value(src));
        }
    };
    let plan = state.transient.iterations.selected(index);
    state.global_instruction_count += 3 + u64::from(plan.count) + u64::from(compute.is_some());
    let Some(update) = update else {
        publish(&mut state.registers, plan, plan.live);
        state.call_stack.set_pc(plan.resume);
        return Some(resume);
    };
    state.global_instruction_count += 1;
    if direct && let Some(sum) = update.result {
        // From here the receiver has advanced. Even a failed constructor
        // must expose the original slot versions and its own charged PC.
        state.global_instruction_count += 1;
        state.set_pc(sum.end);
        let result = extended::make_variant_with(
            state,
            sum.dst,
            sum.type_id,
            sum.tag,
            sum.fields,
            |s, reg| {
                s.transient
                    .iterations
                    .selected(index)
                    .payload(reg)
                    .map(value)
                    .unwrap_or_else(|| s.get_reg(reg))
            },
            |s, window| {
                let plan = s.transient.iterations.selected_mut(index);
                let live = match window {
                    None => plan.live,
                    Some(w) => match &plan.returning {
                        Some(ret) => ret.surviving,
                        None => plan.compose(sum.dst, w),
                    },
                };
                publish(&mut s.registers, plan, live);
            },
        );
        return Some((update.end as usize, Opcode::Extended, result));
    }
    publish(&mut state.registers, plan, plan.live);
    state.set_pc(update.end);
    let stored = if direct {
        Ok(DispatchResult::Continue)
    } else {
        memory_collections::set_field(state, owner, update.field as usize, update.src)
    };
    let Some(sum) = update
        .result
        .filter(|_| matches!(stored, Ok(DispatchResult::Continue)))
    else {
        return Some((update.site as usize, Opcode::SetF, stored));
    };
    state.global_instruction_count += 1;
    state.set_pc(sum.end);
    let result = extended::make_variant_typed(state, sum.dst, sum.type_id, sum.tag, sum.fields);
    Some((update.end as usize, Opcode::Extended, result))
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/iteration.rs"]
mod tests;

pub(super) use cycle::closed_route;
