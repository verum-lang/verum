//! A Bind* instruction consumes its own CallM. Only the positive result of
//! matching a closed receiver declaration is independent of the caller's
//! frame. Plain CallM and redispatch at the embedded opcode cannot use it.
use super::application::Nominal;
use crate::interpreter::stack::ConcreteArguments;
use super::{Arc, BoundCache, FunctionId, Maybe, SLOTS, TypeRef, VbcModule};
use crate::instruction::{Reg, RegRange};
use crate::interpreter::InterpreterState;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::interpreter) struct Site {
    caller: FunctionId,
    pc: u32,
    limit: u32,
    protocol: bool,
}

impl Site {
    /// PC is the start of the first encoded type after the sub-opcode.
    #[inline]
    pub(in crate::interpreter) fn current(state: &InterpreterState, protocol: bool) -> Maybe<Self> {
        if state.pending_call_witness.is_some()
            || state.pending_deref_receiver.is_some()
            || state.method_profile.is_some()
        {
            return None;
        }
        let frame = state.call_stack.current()?;
        Some(Self {
            caller: frame.function,
            pc: frame.pc,
            limit: frame.operand_end,
            protocol,
        })
    }

    /// Check the input as encoded, never a substituted type. An open witness
    /// can have different meanings on two executions of the very same PC.
    pub(in crate::interpreter) fn accepts(ty: &TypeRef) -> bool {
        Nominal::closed(ty).is_some()
    }

    fn slot(self) -> usize {
        let key = self.caller.0.wrapping_mul(0x85eb_ca77) ^ self.pc.wrapping_mul(0x9e37_79b1);
        (key ^ (key >> 16)) as usize & (SLOTS - 1)
    }
}

/// No receiver value, address, slot generation or frame-specific permission.
#[derive(Clone, Debug)]
pub(in crate::interpreter) struct Plan {
    pub target: FunctionId,
    pub resume: u32,
    pub receiver: Reg,
    pub args: RegRange,
    pub dst: Reg,
    pub witnesses: Maybe<Arc<[TypeRef]>>,
}

impl Plan {
    pub(in crate::interpreter) fn accepts(witnesses: &[TypeRef]) -> bool {
        ConcreteArguments::from_witnesses(witnesses).is_some()
    }
}

impl BoundCache {
    #[inline]
    pub(in crate::interpreter) fn prefix(&self, module: &Arc<VbcModule>, key: Site) -> Maybe<Plan> {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        let (site, plan) = self.prefixes.get(key.slot())?.as_ref()?;
        (*site == key).then(|| plan.clone())
    }

    pub(in crate::interpreter) fn record_prefix(
        &mut self,
        module: &Arc<VbcModule>,
        key: Site,
        plan: Plan,
    ) {
        self.prepare(module);
        if self.prefixes.is_empty() {
            self.prefixes.resize(SLOTS, None);
        }
        self.prefixes[key.slot()] = Some((key, plan));
    }
}
