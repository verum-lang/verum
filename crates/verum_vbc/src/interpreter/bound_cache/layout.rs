//! Positive answers to TypeLayout in a specific caller and witness environment.
//! The immutable image fixes the operand bytes, binders and declaration graph.
//! The frame supplies the instruction envelope and the actual generic arguments.
use super::{Arc, FunctionId, Maybe};
use crate::instruction::LayoutProperty;
use crate::interpreter::{InterpreterState, stack::ConcreteArguments};
use crate::target_layout::TargetLayout;

const SLOTS: usize = 32;
const _: () = assert!(SLOTS * std::mem::size_of::<Maybe<Answer>>() <= 2048);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::interpreter) struct Query {
    caller: FunctionId,
    pc: u32,
    end: u32,
    property: LayoutProperty,
    arguments: Maybe<ConcreteArguments>,
    machine: TargetLayout,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Answer {
    query: Query,
    resume: u32,
    // Retain the mathematical result only. Boxing and register writes still
    // occur in the executing thread, including for values outside InlineInt.
    value: u64,
}

impl Query {
    /// PC follows the destination and property, at the first type byte.
    #[inline]
    pub(in crate::interpreter) fn current(
        state: &InterpreterState,
        property: LayoutProperty,
        machine: TargetLayout,
    ) -> Maybe<Self> {
        let frame = state.call_stack.current()?;
        let arguments = match state.call_stack.current_generic_witnesses() {
            None => None,
            Some(items) => Some(ConcreteArguments::from_witnesses(items)?),
        };
        Some(Self {
            caller: frame.function,
            pc: frame.pc,
            end: frame.operand_end,
            property,
            arguments,
            machine,
        })
    }

    #[inline]
    fn slot(self) -> usize {
        let args = match self.arguments {
            Some(ConcreteArguments::One(a)) => a.0,
            Some(ConcreteArguments::Two([a, b])) => a.0 ^ b.0.rotate_left(16),
            _ => 0,
        };
        let hash = self.caller.0.wrapping_mul(0x85eb_ca77)
            ^ self.pc.wrapping_mul(0x9e37_79b1)
            ^ args.wrapping_mul(0xc2b2_ae3d);
        (hash ^ (hash >> 16)) as usize & (SLOTS - 1)
    }

    #[inline]
    pub(in crate::interpreter) fn cached(self, state: &mut InterpreterState) -> Maybe<u64> {
        if state.bound_cache.owner.as_ptr() != Arc::as_ptr(&state.module) {
            return None;
        }
        let answer = (*state.bound_cache.layouts.get(self.slot())?)?;
        if answer.query != self {
            return None;
        }
        #[cfg(test)]
        {
            state.bound_cache.layout_hits += 1;
        }
        state.set_pc(answer.resume);
        Some(answer.value)
    }

    pub(in crate::interpreter) fn remember(self, state: &mut InterpreterState, value: u64) {
        let resume = state.pc();
        let cache = &mut state.bound_cache;
        cache.prepare(&state.module);
        if cache.layouts.is_empty() {
            cache.layouts.resize(SLOTS, None);
        }
        cache.layouts[self.slot()] = Some(Answer {
            query: self,
            resume,
            value,
        });
    }
}
