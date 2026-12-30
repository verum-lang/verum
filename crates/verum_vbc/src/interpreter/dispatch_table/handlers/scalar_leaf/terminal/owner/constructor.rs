//! Lower a constructor and its by-value transfer once per verified site.
//! Only immediates and control-flow facts survive in the proof table. The
//! actual call edges, ownership, budgets and both exits are checked again
//! before the first visible write or heap reservation.
use super::super::{
    closed, eligible,
    env_flags::{self, Flag},
};
use super::{I, InterpreterState, Maybe, Reg, TypeId, TypeKind, Value};
use crate::{
    bytecode::decode_instruction,
    instruction::{Opcode, RegRange},
    interpreter::{dispatch_table::may_publish, registers::FrameSlots},
    module::FunctionId,
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

const WIDTH: usize = 64;
const FIELDS: usize = 8;
const MAX_STEPS: usize = WIDTH;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(in crate::interpreter::dispatch_table::handlers::scalar_leaf::terminal) struct Site {
    caller: FunctionId,
    pc: u32,
    root: Reg,
    owner: TypeId,
    count: u8,
}

#[derive(Clone, Copy)]
pub(in crate::interpreter::dispatch_table::handlers::scalar_leaf::terminal) struct Recipe {
    fields: [Value; FIELDS],
    layout: FrameSlots,
    aliases: u64,
    writes: u64,
    call: closed::Edge,
    args: RegRange,
    resume: u32,
    steps: u64,
    header: u32,
    landing: u32,
}

pub(in crate::interpreter::dispatch_table::handlers::scalar_leaf::terminal) type Recipes =
    crate::interpreter::transient::ProofSlots<Site, Recipe, 256>;

#[cold]
fn lower(
    module: &crate::module::VbcModule,
    f: &crate::module::FunctionDescriptor,
    site: Site,
) -> Maybe<Recipe> {
    let Site {
        root,
        owner,
        count,
        pc,
        ..
    } = site;
    let count = usize::from(count);
    let mut layout = FrameSlots::new(f.register_count)?;
    let mut mark = |r: Reg| layout.insert(r);
    let ty = module.get_type(owner)?;
    if ty.kind != TypeKind::Record || ty.fields.len() != count || ty.drop_fn.is_some() {
        return None;
    }
    let start = f.bytecode_offset as usize;
    let code = module
        .bytecode
        .get(start..start.checked_add(f.bytecode_length as usize)?)?;
    let mut pc = pc as usize;
    let mut writes = mark(root)?;
    let mut aliases = writes;
    let mut slots = [Value::unit(); WIDTH];
    let mut fields = [Value::unit(); FIELDS];
    let mut defined = 0u16;
    let mut transfer = None;
    let mut steps = 0;
    // Walk value definitions, independent of field order and register naming.
    // Inputs must be locally defined immediates. No speculative boxing or
    // parsing of unbounded type, payload or variable-arity operands.
    for _ in 0..MAX_STEPS {
        let op = Opcode::from_byte(*code.get(pc)?)?;
        if !matches!(
            op,
            Opcode::LoadI
                | Opcode::LoadFalse
                | Opcode::LoadTrue
                | Opcode::SetF
                | Opcode::Mov
                | Opcode::Call
                | Opcode::TryBegin
        ) {
            return None;
        }
        let operand = pc.checked_add(1)?;
        let inst = decode_instruction(code, &mut pc).ok()?;
        steps += 1;
        let (dst, scalar) = match inst {
            I::LoadI { dst, value } => {
                let n = i64::from(value);
                if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n) {
                    return None;
                }
                (dst, Value::from_i64(n))
            }
            I::LoadFalse { dst } | I::LoadTrue { dst } => {
                (dst, Value::from_bool(op == Opcode::LoadTrue))
            }
            I::Mov { dst, src } if writes & mark(src)? != 0 => {
                if aliases & mark(src)? != 0 {
                    writes |= mark(dst)?;
                    aliases |= mark(dst)?;
                    continue;
                }
                (dst, slots[mark(src)?.trailing_zeros() as usize])
            }
            I::SetF {
                obj,
                field_idx,
                value,
            } if transfer.is_none() => {
                let i = field_idx as usize;
                if i >= count
                    || aliases & mark(obj)? == 0
                    || defined & (1 << i) != 0
                    || (writes & !aliases) & mark(value)? == 0
                {
                    return None;
                }
                fields[i] = slots[mark(value)?.trailing_zeros() as usize];
                defined |= 1 << i;
                continue;
            }
            I::Call { dst, func_id, args } if transfer.is_none() => {
                if defined != (1u16 << count) - 1
                    || args.count != 1
                    || dst != args.start
                    || aliases & mark(dst)? == 0
                {
                    return None;
                }
                transfer = Some((
                    closed::Edge {
                        pc: operand.try_into().ok()?,
                        target: module.resolved_function_id(func_id),
                        witness: None,
                    },
                    args,
                    u32::try_from(pc).ok()?,
                ));
                continue;
            }
            I::TryBegin { handler_offset } => {
                let landing = pc.checked_add_signed(handler_offset as isize)?;
                let (call, args, resume) = transfer?;
                if landing <= pc || landing >= code.len() {
                    return None;
                }
                return Some(Recipe {
                    layout,
                    fields,
                    aliases,
                    writes,
                    call,
                    args,
                    resume,
                    steps,
                    header: pc.try_into().ok()?,
                    landing: landing.try_into().ok()?,
                });
            }
            _ => return None,
        };
        let bit = mark(dst)?;
        if aliases & bit != 0 {
            return None;
        }
        writes |= bit;
        slots[bit.trailing_zeros() as usize] = scalar;
    }
    None
}

pub(super) struct Prefix {
    layout: FrameSlots,
    pub(super) fields: [Value; FIELDS],
    pub(super) aliases: u64,
    pub(super) writes: u64,
    pub(super) transfer: FunctionId,
    pub(super) transfer_width: u16,
    pub(super) header: u32,
    pub(super) landing: u32,
    pub(super) end: u64,
}

impl Prefix {
    pub(super) fn consumed_by(&self, receiver: Reg, result: Reg) -> bool {
        let aliases = self.layout.set(self.aliases);
        receiver != result
            && self.aliases.count_ones() == 2
            && aliases.contains(receiver)
            && aliases.contains(result)
    }
}

/// Called *after decoding* New but before touching the allocator or writing
/// a register. The real dispatcher has charged precisely that opcode.
pub(super) fn preview(
    state: &mut InterpreterState,
    root: Reg,
    owner: TypeId,
    count: usize,
) -> Maybe<Prefix> {
    let frame = state.call_stack.current()?;
    let caller = frame.function;
    let f = state.module.get_function(caller)?;
    let depth = state.call_stack.depth();
    let top = frame.reg_base.checked_add(u32::from(frame.reg_count))?;
    let pc = frame.pc;
    if owner.0 < TypeId::FIRST_USER
        || owner == TypeId::TEXT
        || owner == TypeId::SHARED
        || !(1..=FIELDS).contains(&count)
        || frame.reg_count != f.register_count
        || !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || top as usize != state.registers.top()
        || !eligible(state, caller)
        || !state.call_stack.can_push()
        || state.transient.observes_branch()
        || state.transient.pending_projection()
        || state.pending_deref_receiver.is_some()
        || state.method_profile.is_some()
        || state.pending_call_witness.is_some()
        || !state.pending_drops.is_empty()
        || env_flags::dispatch_trace_mask() != 0
        || env_flags::is_set(Flag::TrapSelfref)
        || env_flags::is_set(Flag::TraceDeref)
        || state
            .exception_handlers
            .peek()
            .is_some_and(|h| h.stack_depth > depth)
    {
        return None;
    }
    let key = Site {
        caller,
        pc,
        root,
        owner,
        count: count as u8,
    };
    let table = &mut state.transient.leaves.terminal.constructors;
    let slot = table.slot(pc ^ caller.0, key, || lower(&state.module, f, key))?;
    let (_, recipe) = table.selected(slot)?;
    let Recipe {
        layout,
        fields,
        aliases,
        writes,
        call,
        args,
        resume,
        steps,
        header,
        landing,
    } = *recipe;
    let target = call.target;
    let selected = call.selected(state, caller)?;
    let terminal = &state.transient.leaves.terminal;
    let idx = terminal.index.get(target.0 as usize)?.checked_sub(1)?;
    let plan = terminal.plans.get(usize::from(idx))?;
    let identity = plan.transfer?;
    let end = state
        .global_instruction_count
        .checked_add(steps)?
        .checked_add(u64::from(plan.steps))?;
    if selected.target != target
        || selected.args != args
        || selected.dst != args.start
        || selected.registers != plan.width
        || selected.resume != resume
        || identity.id != owner
        || identity.payload_bytes as usize != count * size_of::<Value>()
        || !eligible(state, target)
        || !state
            .conventions
            .checked_value_edge(&state.module, caller, target)
        || !state.registers.can_repeat_frame(top, plan.width, 1)
        || !state
            .transient
            .local_lists
            .permits_owner_prefix(state, layout.set(writes), 0u64.into(), 0u64.into())
        || (state.config.max_instructions != 0 && end > state.config.max_instructions)
        || !may_publish(state, state.global_instruction_count, end)
    {
        return None;
    }
    Some(Prefix {
        layout,
        fields,
        aliases,
        writes,
        transfer: target,
        transfer_width: plan.width,
        header,
        landing,
        end,
    })
}

pub(in crate::interpreter::dispatch_table::handlers) fn execute_owner(
    state: &mut InterpreterState,
    root: Reg,
    owner: TypeId,
    count: usize,
) -> bool {
    use crate::interpreter::dispatch_table::handlers::iteration;
    use crate::{
        instruction::ExtendedSubOpcode as Ext, interpreter::bound_cache::prefix::Site as BoundSite,
    };
    let Some(prefix) = preview(state, root, owner, count) else {
        return false;
    };
    let Some(frame) = state.call_stack.current() else {
        return false;
    };
    let caller = frame.function;
    // Only an ordinary method binding with a warmed, mutable unary edge
    // can consume this record. No recursive type decoding at New.
    let Some(f) = state.module.get_function(caller) else {
        return false;
    };
    let Some(at) = (f.bytecode_offset as usize).checked_add(prefix.header as usize) else {
        return false;
    };
    if prefix
        .header
        .checked_add(2)
        .is_none_or(|n| n > f.bytecode_length)
        || state
            .module
            .bytecode
            .get(at..)
            .and_then(|s| s.first_chunk::<2>())
            != Some(&[Opcode::Extended as u8, Ext::BindMethodReceiver as u8])
    {
        return false;
    }
    let Some(key) = BoundSite::preview_header(state, prefix.header, false) else {
        return false;
    };
    let Some(edge) = state.bound_cache.prefix(&state.module, key) else {
        return false;
    };
    if !edge.can_repeat()
        || !prefix.consumed_by(edge.receiver, edge.dst)
        || edge.resume >= prefix.landing
        || edge.resume <= prefix.header
        || !state
            .conventions
            .checked_mutable_edge(&state.module, caller, edge.target)
        || !eligible(state, edge.target)
    {
        return false;
    }
    let Some(ty) = state
        .module
        .get_function(prefix.transfer)
        .map(|f| &f.return_type)
    else {
        return false;
    };
    let Some(work) = state
        .drop_plans
        .as_deref()
        .and_then(|cache| cache.find(&state.module, ty))
        .and_then(|p| p.flat)
    else {
        return false;
    };
    if work > state.config.typed_copy_limits.max_work || work != count + 2 {
        return false;
    }
    iteration::closed_route(
        state,
        &edge,
        prefix.header,
        prefix.landing,
        prefix.layout.set(prefix.writes),
        prefix.transfer_width,
        prefix.end,
        &prefix.fields[..count],
        prefix.transfer,
    )
}
