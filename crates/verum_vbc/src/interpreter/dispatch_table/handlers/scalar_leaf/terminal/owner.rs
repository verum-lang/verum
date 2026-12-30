//! One SSA value can have several names but still only one owner. A
//! closed transfer uses no storage operations, conversions or borrowed
//! inputs. Keep the actual heap record live in the parent across the call.
use super::{
    FunctionDescriptor, I, InterpreterState, List, MAX_BYTES, Maybe, ParameterConvention, Plan,
    Reg, SLOTS, STEPS, TypeId, TypeRef, Value,
};
use crate::{interpreter::heap::OBJECT_HEADER_SIZE, types::TypeKind};

#[derive(Clone, Copy)]
pub(super) struct Transfer {
    id: TypeId,
    payload_bytes: u32,
    aliases: u32,
}

pub(super) fn candidate(f: &FunctionDescriptor) -> bool {
    f.owned_value_parameters
        && f.params.len() == 1
        && matches!(f.return_type, TypeRef::Concrete(id) | TypeRef::Instantiated {base:id,..} if id.0 >= TypeId::FIRST_USER)
}

impl Transfer {
    #[cold]
    pub(super) fn build(state: &InterpreterState, f: &FunctionDescriptor) -> Maybe<Plan> {
        let [param] = f.params.as_slice() else {
            return None;
        };
        if !(1..=SLOTS).contains(&usize::from(f.register_count))
            || f.bytecode_length as usize > MAX_BYTES
            || f.is_generic
            || f.is_gpu_only
            || !f.type_params.is_empty()
            || !f.contexts.is_empty()
            || f.closure_capture_count.is_some()
            || f.invocation_type_params != 0
            || param.is_mut
            || param.default.is_some()
            || ParameterConvention::checked(f).ok()? != ParameterConvention::Owned
        {
            return None;
        }
        // Bound comparison depth even for untrusted structural signatures.
        let (id, arity) = match &f.return_type {
            TypeRef::Concrete(id) => (*id, 0),
            TypeRef::Instantiated { base, args }
                if args.len() <= SLOTS
                    && args.iter().all(|ty| matches!(ty, TypeRef::Concrete(_))) =>
            {
                (*base, args.len())
            }
            _ => return None,
        };
        let desc = state.module.get_type(id)?;
        if id.0 < TypeId::FIRST_USER
            || desc.kind != TypeKind::Record
            || !desc.variants.is_empty()
            || desc.type_params.len() != arity
            || param.type_ref != f.return_type
            || f.semantic_return.as_ref() != Some(&f.return_type)
            || !matches!(f.semantic_params.as_ref()?.as_slice(), [Some(t)] if t==&f.return_type)
        {
            return None;
        }
        // New and NewG allocate one Value per field (at least one).
        // The target ABI's descriptor size is not the VM allocation size.
        let payload_bytes =
            u32::try_from(desc.fields.len().max(1).checked_mul(size_of::<Value>())?).ok()?;
        let offset = f.bytecode_offset as usize;
        let body = state
            .module
            .bytecode
            .get(offset..offset.checked_add(f.bytecode_length as usize)?)?;
        let width = f.register_count;
        let mut aliases = 1_u32;
        let mut pc = 0;
        let mut active = false;
        let mut landing = None;
        for steps in 1..=STEPS {
            let site = pc as u32;
            match super::super::decode(body, &mut pc)?.1 {
                I::Mov { dst, src }
                    if src.0 < width && dst.0 < width && aliases & (1 << src.0) != 0 =>
                {
                    aliases |= 1 << dst.0
                }
                I::TryBegin { handler_offset } if !active => {
                    let handler = pc.checked_add_signed(handler_offset as isize)?;
                    if handler >= body.len()
                        || handler <= pc
                        || landing.is_some_and(|end| end != handler)
                    {
                        return None;
                    }
                    landing = Some(handler);
                    active = true;
                }
                I::TryEnd if active => active = false,
                I::Ret { value }
                    if !active
                        && value.0 < width
                        && aliases & (1 << value.0) != 0
                        && pc == landing.unwrap_or(body.len()) =>
                {
                    // No admitted instruction can throw after the transaction
                    // checks. The pad is unreachable on this edge. In every
                    // other case the VM executes its original handler stack.
                    return Some(Plan {
                        inputs: 1,
                        width,
                        steps: steps as u8,
                        return_pc: site,
                        end: pc as u32,
                        increments: List::from_elem(2, usize::from(width)),
                        transfer: Some(Self {
                            id,
                            payload_bytes,
                            aliases,
                        }),
                        ..Plan::default()
                    });
                }
                _ => return None,
            }
        }
        None
    }

    pub(super) fn accepts(self, state: &InterpreterState, arg: Value) -> bool {
        arg.is_regular_ptr()
            && state
                .heap
                .get_object(arg.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
                .is_some_and(|o| o.type_id() == self.id && o.size() == self.payload_bytes)
    }

    // Host inspection can still see inactive slots. Keep the entry's
    // physical bits as well as its push/pop generation deltas.
    pub(super) fn retired(self, state: &mut InterpreterState, base: u32, width: u16, arg: Value) {
        for i in 0..width {
            state.registers.set(
                base,
                Reg(i),
                if self.aliases & (1 << i) != 0 {
                    arg
                } else {
                    Value::unit()
                },
            );
        }
    }
}

#[cfg(test)]
#[path = "../../../../../../tests/interpreter/terminal_owner.rs"]
mod tests;

pub(super) mod constructor;
pub(in crate::interpreter::dispatch_table::handlers) use constructor::execute_owner;
