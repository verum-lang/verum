//! Lower short pure leaf bodies to one guarded scalar expression per exit.
//! Entry has already validated the selected frame. Ret, stack lifetimes,
//! caller transfer and every slow exit remain owned by the dispatch table.
//! Copy propagation builds final slot values, with explicit CBGR retirements.

use super::super::{InterpreterState, POLL_MASK};
use super::{cbgr, cbgr_helpers, scalar_run};
use crate::{
    bytecode::decode_instruction,
    encoding,
    instruction::{ArithSubOpcode, CbgrSubOpcode, ExtendedSubOpcode, Instruction as I, Opcode, Reg},
    interpreter::{
        env_flags::{self, Flag},
        transient,
    },
    module::{FunctionId, VbcModule},
    types::{TypeId, TypeParamId, TypeRef},
    value::Value,
};
use verum_common::{List, Maybe};

mod region;
mod terminal;
pub(in super::super) use terminal::terminal_return;
pub(super) use terminal::{PrivateCall, linked_call, linked_method, preview_method, selected_call};

const SLOTS: usize = 8;
const MAX_STEPS: usize = 16;
const MAX_BYTES: usize = 96;
const MAX_PLANS: usize = 4096;
const REJECTED: u16 = u16::MAX;

#[derive(Clone, Copy)]
enum Source {
    Argument(u8),
    Literal(i32),
    Condition,
    Result,
    Unit,
}

#[derive(Clone, Copy)]
struct Expression {
    op: Opcode,
    lhs: Source,
    rhs: Source,
}

#[derive(Clone, Copy)]
enum Computation {
    Arithmetic(Expression),
    SliceLength(u8),
}

struct Exit {
    result: Computation,
    writes: List<(Reg, Source)>,
    drops: List<Reg>,
    steps: u64,
    resume: u32,
}

struct Plan {
    slots: u16,
    inputs: u8,
    witness: Maybe<TypeParamId>,
    test: Maybe<Expression>,
    fallthrough: Exit,
    taken: Maybe<Exit>,
}

// Zero means unseen. A negative decision costs two bytes, even in a large
// image. No register address, Value, decoded owner or witness survives a call.
#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    index: List<u16>,
    plans: List<Plan>,
    regions: region::Cache,
    terminal: terminal::Cache,
}

impl Cache {
    fn lookup(&mut self, module: &VbcModule, id: FunctionId) -> Maybe<usize> {
        let key = id.0 as usize;
        if key >= 65536 {
            return None;
        }
        if self.index.len() <= key {
            self.index.resize((key + 1).next_power_of_two(), 0);
        }
        let slot = &mut self.index[key];
        if *slot == 0 {
            *slot = REJECTED;
            if self.plans.len() >= MAX_PLANS {
                return None;
            }
            let f = module.get_function(id)?;
            if f.register_count as usize > SLOTS
                || f.arity() > 2
                || f.bytecode_length as usize > MAX_BYTES
            {
                return None;
            }
            let start = f.bytecode_offset as usize;
            let code = module
                .bytecode
                .get(start..start.checked_add(f.bytecode_length as usize)?)?;
            let plan = prepare(code, f.register_count, f.arity())?;
            self.plans.push(plan);
            *slot = self.plans.len() as u16;
        }
        (*slot != REJECTED).then_some(usize::from(*slot) - 1)
    }
}

#[derive(Clone)]
struct Path {
    locals: [Maybe<Source>; SLOTS],
    changed: u8,
    witness: Maybe<TypeParamId>,
    drops: List<Reg>,
    result: Maybe<Computation>,
    pc: usize,
    steps: u64,
}

impl Path {
    fn write(&mut self, slots: u16, dst: Reg, value: Source) -> Maybe<()> {
        if dst.0 >= slots {
            return None;
        }
        self.locals[usize::from(dst.0)] = Some(value);
        self.changed |= 1 << dst.0;
        Some(())
    }
    fn read(&self, src: Reg) -> Maybe<Source> {
        *self.locals.get(usize::from(src.0))?
    }
    fn input(&self, src: Reg) -> Maybe<Source> {
        match self.read(src)? {
            v @ (Source::Literal(_) | Source::Argument(_)) => Some(v),
            _ => None,
        }
    }
    fn finish(self, reg: Reg) -> Maybe<Exit> {
        self.read(reg)?;
        let mut writes = List::new();
        for i in 0..SLOTS {
            if self.changed & (1 << i) != 0 {
                writes.push((Reg(i as u16), self.locals[i]?));
            }
        }
        Some(Exit {
            result: self.result?,
            writes,
            drops: self.drops,
            steps: self.steps,
            resume: self.pc as u32,
        })
    }
}

// Restrict decoding itself before handing bytes to the general reader.
// Admit only flat scalar operands, never arbitrary nested type expressions.
fn decode(code: &[u8], pc: &mut usize) -> Maybe<(Opcode, I)> {
    let opcode = Opcode::from_byte(*code.get(*pc)?)?;
    match opcode {
        // Compiler-generated exception pads can follow the last normal
        // return. Decode their operand-free terminator for boundaries only.
        // The path compiler rejects it on either executable successor.
        Opcode::Extended if *code.get(*pc + 1)? == ExtendedSubOpcode::RethrowException as u8 => {}
        Opcode::CbgrExtended => {
            // Check the complete canonical envelope before the instruction
            // reader copies any payload. All leaf slots use single-byte Regs.
            let &[sub, 2, dst, src] = code.get(*pc + 1..*pc + 5)? else {
                return None;
            };
            if sub != CbgrSubOpcode::SliceLen as u8 || usize::from(dst.max(src)) >= SLOTS {
                return None;
            }
        }
        Opcode::Extended => {
            if *code.get(*pc + 1)? != ExtendedSubOpcode::DropTyped as u8 {
                return None;
            }
            let mut pos = *pc + 2;
            encoding::decode_reg(code, &mut pos).ok()?;
            if !matches!(*code.get(pos)?, crate::bytecode::CONCRETE_TYPE_TAG | 0x01) {
                return None;
            }
        }
        Opcode::ArithExtended
        | Opcode::LoadI
        | Opcode::Mov
        | Opcode::Ret
        | Opcode::TryBegin
        | Opcode::TryEnd
        | Opcode::Jmp
        | Opcode::JmpNot
        | Opcode::JmpIf
        | Opcode::AddI
        | Opcode::SubI
        | Opcode::MulI
        | Opcode::LeI
        | Opcode::LtI
        | Opcode::GtI
        | Opcode::GeI => {}
        _ => return None,
    }
    Some((opcode, decode_instruction(code, pc).ok()?))
}

fn arithmetic(sub: u8, bytes: &[u8]) -> Maybe<(Opcode, Reg, Reg, Reg)> {
    let op = match ArithSubOpcode::from_byte(sub)? {
        ArithSubOpcode::PolyAdd => Opcode::AddI,
        ArithSubOpcode::PolySub => Opcode::SubI,
        ArithSubOpcode::PolyMul => Opcode::MulI,
        _ => return None,
    };
    let mut p = 0;
    let mut read = || encoding::decode_reg(bytes, &mut p).ok();
    let regs = (op, read()?, read()?, read()?);
    (p == bytes.len()).then_some(regs)
}

// At most one fork. A taken target is checked against instruction starts
// from a single linear decode. Both successors must terminate in a Ret.
#[cold]
fn prepare(code: &[u8], slots: u16, arity: usize) -> Maybe<Plan> {
    if arity > 2 || arity > slots as usize || slots as usize > SLOTS || code.len() > MAX_BYTES {
        return None;
    }
    let mut starts = [false; MAX_BYTES];
    let mut pc = 0;
    let mut ops = List::new();
    while pc < code.len() {
        if ops.len() >= MAX_STEPS {
            return None;
        }
        starts[pc] = true;
        let start = pc;
        let (op, i) = decode(code, &mut pc)?;
        ops.push((start, pc, op, i));
    }
    // Check the whole body, including skipped ranges and bytes after Ret.
    // A projection may commute only with copies. In particular a branch,
    // retirement or handler installation cannot precede a speculative read.
    if ops.iter().any(|(_, _, op, _)| *op == Opcode::CbgrExtended)
        && ops.iter().any(|(_, end, op, _)| {
            !matches!(op, Opcode::Mov | Opcode::CbgrExtended)
                && !(*op == Opcode::Ret && *end == code.len())
        })
    {
        return None;
    }
    let mut path = Path {
        locals: [None; SLOTS],
        changed: 0,
        witness: None,
        drops: List::new(),
        result: None,
        pc: 0,
        steps: 0,
    };
    for i in 0..arity {
        path.locals[i] = Some(Source::Argument(i as u8))
    }
    let mut test = None;
    let mut branch = None;
    let mut guarded = false;
    let mut fallthrough = None;
    let mut jump_on = false;
    let destination = |pc: usize, offset: i32| {
        let next = pc.checked_add(usize::try_from(offset).ok()?)?;
        starts.get(next).copied()?.then_some(next)
    };
    loop {
        let (_, after, op, i) = ops.iter().find(|(p, ..)| *p == path.pc)?;
        if let I::Ret { value } = i {
            if guarded || (test.is_some() && branch.is_none() && fallthrough.is_none()) {
                return None;
            }
            let witness = path.witness;
            let exit = path.finish(*value)?;
            if let Some(other) = branch.take() {
                fallthrough = Some((exit, witness));
                path = other;
                continue;
            }
            let (fallthrough, taken) = if let Some((first, old)) = fallthrough {
                if old != witness {
                    return None;
                }
                if jump_on {
                    (first, Some(exit))
                } else {
                    (exit, Some(first))
                }
            } else {
                (exit, None)
            };
            return Some(Plan {
                slots,
                inputs: arity as u8,
                witness,
                test,
                fallthrough,
                taken,
            });
        }
        path.pc = *after;
        path.steps += 1;
        match i {
            I::LoadI { dst, value } => {
                path.write(slots, *dst, Source::Literal((*value).try_into().ok()?))?
            }
            I::Mov { dst, src } => path.write(slots, *dst, path.read(*src)?)?,
            I::CmpI { dst, a, b, .. } if test.is_none() => {
                test = Some(Expression {
                    op: *op,
                    lhs: path.input(*a)?,
                    rhs: path.input(*b)?,
                });
                path.write(slots, *dst, Source::Condition)?;
            }
            I::BinaryI { .. } | I::ArithExtended { .. } if path.result.is_none() => {
                let (op, dst, a, b) = match i {
                    I::BinaryI { dst, a, b, .. } => (*op, *dst, *a, *b),
                    I::ArithExtended { sub_op, operands } => arithmetic(*sub_op, operands)?,
                    _ => return None,
                };
                path.result = Some(Computation::Arithmetic(Expression {
                    op,
                    lhs: path.input(a)?,
                    rhs: path.input(b)?,
                }));
                path.write(slots, dst, Source::Result)?;
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == CbgrSubOpcode::SliceLen as u8 && path.result.is_none() =>
            {
                let &[dst, src] = operands.as_slice() else { return None };
                let Source::Argument(input) = path.read(Reg(src.into()))? else {
                    return None;
                };
                path.result = Some(Computation::SliceLength(input));
                path.write(slots, Reg(dst.into()), Source::Result)?;
            }
            I::DropTyped { src, type_ref } => {
                path.read(*src)?;
                match type_ref {
                    TypeRef::Concrete(TypeId::INT) => {}
                    TypeRef::Generic(id) if path.witness.is_none_or(|v| v == *id) => {
                        path.witness = Some(*id)
                    }
                    _ => return None,
                }
                path.drops.push(*src);
                path.write(slots, *src, Source::Unit)?;
            }
            I::JmpNot { cond, offset } | I::JmpIf { cond, offset }
                if !guarded
                    && branch.is_none()
                    && fallthrough.is_none()
                    && matches!(path.read(*cond), Some(Source::Condition)) =>
            {
                jump_on = matches!(i, I::JmpIf { .. });
                let mut other = path.clone();
                other.pc = destination(*after, *offset)?;
                branch = Some(other);
            }
            I::Jmp { offset } => path.pc = destination(*after, *offset)?,
            I::TryBegin { handler_offset }
                if !guarded && destination(*after, *handler_offset).is_some() =>
            {
                guarded = true
            }
            I::TryEnd if guarded => guarded = false,
            _ => return None,
        }
    }
}

impl Source {
    fn value(self, args: [Value; 2], condition: Value, result: Value) -> Value {
        match self {
            Self::Argument(i) => args[usize::from(i)],
            Self::Literal(i) => Value::from_i64(i64::from(i)),
            Self::Unit => Value::unit(),
            Self::Condition => condition,
            Self::Result => result,
        }
    }
}

impl Expression {
    #[inline]
    fn evaluate(self, args: [Value; 2]) -> Maybe<Value> {
        let read = |src: Source| src.value(args, Value::unit(), Value::unit());
        scalar_run::binary(self.op, read(self.lhs), read(self.rhs))
    }
}

/// Only admit direct views and a single checked borrow of a caller slot.
/// A chain through a local or an arbitrary interior address could observe
/// a preceding Mov. Leave those chains and all errors to the original PC.
fn project_length(state: &InterpreterState, base: u32, input: Value) -> Maybe<Value> {
    if state.config.trace_enabled || state.method_profile.is_some()
        || env_flags::dispatch_trace_mask() != 0 || env_flags::is_set(Flag::TrapSelfref)
    {
        return None;
    }
    let view = match cbgr_helpers::live_register_slot(state, input).ok()? {
        Some(slot) if slot < base => state.registers.get_absolute(slot),
        Some(_) => return None,
        None => input,
    };
    if view.is_regular_ptr() {
        if state.cbgr_mutable_ptrs.contains(&(view.as_ptr::<u8>() as usize))
            || !state.heap.contains(view.as_ptr())
        {
            return None;
        }
    } else if view.is_projected_slot() {
        state.heap.projection_len(view).ok()??;
    } else {
        view.try_as_fat_ref()?;
    }
    let length = cbgr::slice_length(state, input).ok()??;
    // A wide length allocates an integer handle. Never speculate on it.
    (crate::value::MIN_SMALL_INT..=crate::value::MAX_SMALL_INT)
        .contains(&length)
        .then(|| Value::from_i64(length))
}

pub(in super::super) fn run(state: &mut InterpreterState, id: FunctionId) -> bool {
    if !transient::verified_entry(state, id)
        || state.config.count_instructions
        || state.turn_yielded
        || state.task_may_suspend
        || state.hessian_input.is_some()
        || state.config.typed_copy_limits.max_work == 0
        || env_flags::is_set(Flag::TraceExceptions)
    {
        return false;
    }
    let Some(frame) = state.call_stack.current() else {
        return false;
    };
    if !frame.parameter_convention_checked
        || frame.function != id
        || frame.operand_end != u32::MAX
        || frame.pc != 0
    {
        return false;
    }
    let Some(key) = state.transient.leaves.lookup(&state.module, id) else {
        return region::run(state, id);
    };
    let plan = &state.transient.leaves.plans[key];
    if plan.slots != frame.reg_count {
        return false;
    }
    let base = frame.reg_base;
    let mut args = [Value::unit(); 2];
    for i in 0..plan.inputs {
        let v = state.registers.get(frame.reg_base, Reg(u16::from(i)));
        if !v.is_inline_int() && !matches!(plan.fallthrough.result, Computation::SliceLength(_)) {
            return false;
        }
        args[usize::from(i)] = v;
    }
    let condition = match plan.test {
        Some(expr) => match expr.evaluate(args) {
            Some(v) => v,
            None => return false,
        },
        None => Value::from_bool(false),
    };
    let exit = match &plan.taken {
        Some(t) if condition.is_truthy() => t,
        _ => &plan.fallthrough,
    };
    let count = state.global_instruction_count;
    let extra = exit.steps - 1;
    if count & POLL_MASK > POLL_MASK - extra
        || (state.config.max_instructions != 0
            && state.config.max_instructions.saturating_sub(count) < extra)
    {
        return false;
    }
    if let Some(binder) = plan.witness
        && (!matches!(
            state.call_stack.current_generic_witnesses(),
            Some([TypeRef::Concrete(TypeId::INT)])
        ) || !matches!(
            state.resolve_generic_witness(&TypeRef::Generic(binder)),
            Ok(TypeRef::Concrete(TypeId::INT))
        ))
    {
        return false;
    }
    // Compute once, since boxing a wide result is observable. Retirements keep their
    // original generation order, then simultaneous assignments publish the
    // complete exit state without copying the plan or borrowing dead slots.
    let computed = match exit.result {
        Computation::Arithmetic(expr) => expr.evaluate(args),
        Computation::SliceLength(input) => project_length(state, base, args[usize::from(input)]),
    };
    let Some(result) = computed else {
        return false;
    };
    for &reg in &exit.drops {
        cbgr::retire_register(&mut state.registers, base, reg);
    }
    for &(reg, src) in &exit.writes {
        state
            .registers
            .set(base, reg, src.value(args, condition, result))
    }
    state.global_instruction_count += extra;
    state.call_stack.set_pc(exit.resume);
    true
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/scalar_leaf.rs"]
mod tests;

pub(in crate::interpreter::dispatch_table::handlers) use terminal::execute_owner;
