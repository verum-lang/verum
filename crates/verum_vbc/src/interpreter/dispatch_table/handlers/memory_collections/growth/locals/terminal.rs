//! At a terminal callback the prepared receiver is the only explicit input.
//! Prove disjointness *before* entry. Never make a callback transparent to
//! ordinary array proofs, carry ownership rights through it, or skip a Drop.
use super::{
    Allocation, FunctionId, InterpreterState, Locals, Maybe, OBJECT_HEADER_SIZE, Object, Reg, Value,
};
use crate::{
    TypeId, TypeRef,
    bytecode::decode_instruction,
    drop_plan::{self, DropPlan},
    instruction::Instruction as I,
    interpreter::dispatch_table::handlers::{flat_drop, memory_collections::direct_record},
};

const LIMIT: usize = 1024;

impl Locals {
    // A resumed or prepopulated frame may have already hidden a slot
    // reference inside an aggregate, even when it takes no arguments.
    pub(super) fn closed_entry(state: &InterpreterState) -> Maybe<FunctionId> {
        let f = state.call_stack.current()?;
        let regs = &state.registers;
        (state.call_stack.depth() == 1
            && f.reg_base == 0
            && f.pc == 0
            && !f.parameter_convention_checked
            && state.exception_handlers.is_empty()
            && regs.top() == usize::from(f.reg_count)
            && regs.top() <= LIMIT
            && crate::interpreter::transient::verified_entry(state, f.function)
            && state.ambient_roots_disjoint(|_| true)
            && state.module.get_function(f.function)?.params.is_empty()
            && state.module.get_function(f.function)?.contexts.is_empty()
            && state
                .module
                .get_function(f.function)?
                .closure_capture_count
                .is_none()
            && (0..regs.top() as u32).all(|i| regs.get_absolute(i).is_unit()))
        .then_some(f.function)
    }

    pub(in crate::interpreter) fn before_glue(
        state: &mut InterpreterState,
        src: Reg,
        value: Value,
        ty: &TypeRef,
        plan: &DropPlan,
    ) {
        let locals = &state.transient.local_lists;
        if locals.closed.is_some()
            && (locals.borrow_depth == 1 || locals.returned.departing(1))
            && let Some(exit) = Exit::check(state, src, value, ty, plan)
        {
            Self::cleanup(state, Some(&exit));
        }
    }
}

pub(super) struct Exit {
    observed: [u64; LIMIT / 64],
    owner: usize,
    words: Object,
}

fn private(state: &InterpreterState, v: Value) -> Maybe<Object> {
    if !v.is_regular_ptr() {
        return None;
    }
    direct_record(state, v)?;
    let ptr = v.as_ptr::<u8>();
    let obj = state
        .heap
        .get_object(ptr.wrapping_add(OBJECT_HEADER_SIZE))?;
    (obj.refcount() == 1
        && obj.header().flags.is_empty()
        && !state.heap.has_projections(ptr.addr()))
    .then_some(obj)
}

// The nominal type cannot exclude hidden references in erased payloads.
// Check even spare slots, since the receiver owns the complete storage.
fn scalar_words(obj: &Object) -> bool {
    let bytes = obj.data_slice();
    bytes.len() <= LIMIT * size_of::<Value>()
        && bytes.len().is_multiple_of(size_of::<Value>())
        && bytes.chunks_exact(8).all(|word| {
            let v = Value::from_bits(u64::from_ne_bytes(word.try_into().unwrap()));
            v.is_inline_int() || v.is_bool() || v.is_float() || v.is_unit()
        })
}

impl Exit {
    fn receiver(state: &InterpreterState, v: Value, plan: &DropPlan) -> Maybe<Self> {
        let DropPlan::Glue {
            owner, function, ..
        } = plan
        else {
            return None;
        };
        let obj = private(state, v)?;
        let callee = state.module.get_function(*function)?;
        if !callee.contexts.is_empty()
            || callee.closure_capture_count.is_some()
            || callee.params.len() != 1
        {
            return None;
        }
        let address = obj.as_ptr().addr();
        let words = if obj.type_id() == TypeId::LIST {
            if !matches!(plan.list_element(&state.module).ok()??, TypeRef::Concrete(id) if id.is_numeric())
                || obj.data_slice().len() != 3 * size_of::<Value>()
            {
                return None;
            }
            let mut fields = obj.data_slice().chunks_exact(8);
            let mut field = || {
                Some(Value::from_bits(u64::from_ne_bytes(
                    fields.next()?.try_into().ok()?,
                )))
            };
            let len = usize::try_from(field()?.try_as_i64()?).ok()?;
            let cap = usize::try_from(field()?.try_as_i64()?).ok()?;
            let storage = private(state, field()?)?;
            if len > cap
                || cap > LIMIT
                || !matches!(storage.type_id(), TypeId::LIST | TypeId::UNIT)
                || storage.size() as usize != cap * size_of::<Value>()
                || !scalar_words(&storage)
            {
                return None;
            }
            storage
        } else {
            let desc = state.module.get_type(*owner)?;
            if obj.type_id() != *owner
                || desc.kind != crate::types::TypeKind::Record
                || desc.fields.len() > LIMIT
                || !desc.fields.iter().all(|field| {
                    matches!(field.declaration_type.as_ref(), Some(TypeRef::Concrete(id)) if id.is_numeric())
                })
                || !scalar_words(&obj)
            {
                return None;
            }
            obj
        };
        Some(Self {
            observed: [0; LIMIT / 64],
            owner: address,
            words,
        })
    }

    fn check(
        state: &InterpreterState,
        src: Reg,
        value: Value,
        ty: &TypeRef,
        plan: &DropPlan,
    ) -> Maybe<Self> {
        let f = state.call_stack.current()?;
        if state.call_stack.depth() != 1
            || state.transient.local_lists.closed != Some(f.function)
            || f.reg_base != 0
            || !f.parameter_convention_checked
            || f.operand_end != u32::MAX
            || !state.registers.direct_access()
            || state.registers.top() != usize::from(f.reg_count)
            || state.current_exception.is_some()
            || state.exception_handlers.len() > 1
        {
            return None;
        }
        let mut exit = Self::receiver(state, value, plan)?;
        exit.observe(src)?;
        let handler = state.exception_handlers.peek();
        if let Some(h) = handler {
            if h.stack_depth != 1 || h.func_id != f.function || h.reg_base != f.reg_base as usize {
                return None;
            }
            exit.tail(state, h.handler_pc, Some((src, ty)), false)?;
        }
        exit.tail(state, f.pc as usize, None, handler.is_some())?;
        Some(exit)
    }

    fn observe(&mut self, reg: Reg) -> Maybe<()> {
        let i = usize::from(reg.0);
        *self.observed.get_mut(i / 64)? |= 1 << (i % 64);
        Some(())
    }

    // A validated Glue consumes its slot before reentry. On exceptional
    // exit only the very same typed cleanup can therefore be vacuous.
    // Bound both tails independently and forbid observers, loops and
    // further destructors. The normal result must already be Unit.
    fn tail(
        &mut self,
        state: &InterpreterState,
        mut pc: usize,
        unwind: Maybe<(Reg, &TypeRef)>,
        mut pop: bool,
    ) -> Maybe<()> {
        let wire = state.current_bytecode()?;
        for _ in 0..64 {
            match decode_instruction(wire, &mut pc).ok()? {
                I::DropTyped { src, type_ref } => {
                    self.observe(src)?;
                    if unwind == Some((src, &type_ref)) || drop_plan::has_trivial_cleanup(&type_ref)
                    {
                        continue;
                    }
                    if !crate::mono::is_concrete_type(&type_ref) {
                        return None;
                    }
                    let plan = drop_plan::build(&state.module, &type_ref).ok()?;
                    flat_drop::flat_work(&state.module, &type_ref, &plan)?;
                }
                I::Nop => {}
                I::TryEnd if pop => pop = false,
                I::Jmp { offset } if unwind.is_none() && offset >= 0 => {
                    pc = pc.checked_add(offset as usize)?
                }
                I::RethrowException if unwind.is_some() => return Some(()),
                I::RetV if !pop && unwind.is_none() => return Some(()),
                I::Ret { value }
                    if !pop
                        && unwind.is_none()
                        && value.0 < state.call_stack.current()?.reg_count =>
                {
                    self.observe(value)?;
                    return state.get_reg(value).is_unit().then_some(());
                }
                _ => return None,
            }
        }
        None
    }

    pub(super) fn permits(
        &self,
        state: &InterpreterState,
        root: Reg,
        owner: &Allocation,
        storage: &Allocation,
        capacity: usize,
    ) -> bool {
        let i = usize::from(root.0);
        let Some(bytes) = capacity.checked_mul(size_of::<Value>()) else {
            return false;
        };
        // Reject headers and full payloads. GetF may expose backing data
        // as an integer. Protected heap and interior references require
        // separate evidence, so decline them without dereferencing.
        let overlaps = |address: usize| {
            let inside = |start: usize, size: usize| {
                address.wrapping_sub(start) < OBJECT_HEADER_SIZE.saturating_add(size)
            };
            inside(owner.address, 3 * size_of::<Value>()) || inside(storage.address, bytes)
        };
        let disjoint = |v: Value| {
            if v.is_cbgr_ref() || overlaps(v.to_bits() as usize) {
                return false;
            }
            if v.is_regular_ptr() {
                return !overlaps(v.as_ptr::<u8>().addr());
            }
            !v.is_int() || v.try_as_i64().is_some_and(|x| !overlaps(x as usize))
        };
        i < LIMIT
            && self.observed[i / 64] & (1 << (i % 64)) == 0
            && state
                .call_stack
                .current()
                .is_some_and(|f| !f.receiver_may_be_borrowed(root))
            && state.ambient_roots_disjoint(|a| !overlaps(a))
            && !overlaps(self.owner)
            && !overlaps(self.words.as_ptr().addr())
            && self.words.data_slice().chunks_exact(8).all(|word| {
                disjoint(Value::from_bits(u64::from_ne_bytes(
                    word.try_into().unwrap(),
                )))
            })
            && (0..state.registers.top() as u32).all(|slot| {
                let v = state.registers.get_absolute(slot);
                // Only the exact owner in its original slot can be
                // cleared by the ticket. A reused output can itself hold
                // an interior pointer and gets no exemption.
                (slot as usize == i
                    && v.is_regular_ptr()
                    && v.as_ptr::<u8>().addr() == owner.address)
                    || disjoint(v)
            })
    }
}
