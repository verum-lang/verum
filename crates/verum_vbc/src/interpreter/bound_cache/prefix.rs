//! A Bind* instruction consumes its own CallM. Keep that proof distinct
//! from an ordinary CallM whose receiver must still pass its live guard.
use super::application::Nominal;
use crate::interpreter::stack::ConcreteArguments;
use super::{Arc, BoundCache, FunctionId, Maybe, SLOTS, StringId, TypeRef, VbcModule};
use crate::instruction::{Reg, RegRange};
use crate::interpreter::{InterpreterState, dispatch_table::conventions::Receiver};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    BindMethod,
    BindProtocol,
    PlainNumeric,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::interpreter) struct Site {
    caller: FunctionId,
    pc: u32,
    limit: u32,
    origin: Origin,
}

impl Site {
    /// PC is the start of the first encoded type after the sub-opcode.
    #[inline]
    pub(in crate::interpreter) fn current(state: &InterpreterState, protocol: bool) -> Maybe<Self> {
        Self::at(state, if protocol { Origin::BindProtocol } else { Origin::BindMethod })
    }

    /// At a loop header the dispatcher has not consumed Extended and its
    /// sub-op yet. Use the same selected site without advancing the real PC.
    pub(in crate::interpreter) fn header(state: &InterpreterState, protocol: bool) -> Maybe<Self> {
        let mut site = Self::current(state, protocol)?;
        site.pc = site.pc.checked_add(2)?;
        Some(site)
    }

    /// Preview a bound edge on the same frame without changing its actual PC.
    pub(in crate::interpreter) fn preview_header(
        state: &InterpreterState,
        pc: u32,
        protocol: bool,
    ) -> Maybe<Self> {
        let mut site = Self::current(state, protocol)?;
        site.pc = pc.checked_add(2)?;
        Some(site)
    }

    /// PC is the first register operand of an unprefixed CallM.
    #[inline]
    pub(in crate::interpreter) fn numeric(state: &InterpreterState) -> Maybe<Self> {
        let site = Self::at(state, Origin::PlainNumeric)?;
        (site.limit == u32::MAX && !state.grad_recording && state.scalar_recording.is_none())
            .then_some(site)
    }

    /// A projected CallM belongs to the caller even when the producer has
    /// no physical frame. Never substitute the live (preflight) PC.
    #[inline]
    pub(in crate::interpreter) fn numeric_opcode(state: &InterpreterState, pc: u32) -> Maybe<Self> {
        let mut site = Self::numeric(state)?;
        site.pc = pc.checked_add(1)?;
        Some(site)
    }

    /// The body is running in a private register window. Preserve the
    /// physical boundary checks and use its own declaration as site owner.
    #[inline]
    pub(in crate::interpreter) fn projected_numeric(
        state: &InterpreterState,
        caller: FunctionId,
        pc: u32,
    ) -> Maybe<Self> {
        let mut key = Self::numeric_opcode(state, pc)?;
        key.caller = caller;
        Some(key)
    }

    #[inline]
    pub(in crate::interpreter) fn parent_numeric(state: &InterpreterState, pc: u32) -> Maybe<Self> {
        let mut site = Self::numeric_opcode(state, pc)?;
        let parent = state.call_stack.parent()?;
        if parent.operand_end != u32::MAX {
            return None;
        }
        site.caller = parent.function;
        Some(site)
    }

    #[inline]
    fn at(state: &InterpreterState, origin: Origin) -> Maybe<Self> {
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
            origin,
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

/// Immutable declaration facts, obtained only after full selection. The
/// plain cases still require a matching live value on every invocation.
/// Receiver convention covers only the first argument, not admission of
/// the frame or the caller/callee parameter-convention check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::interpreter) enum Entry {
    Bound { shape: Receiver, unary: bool },
    Integer,
    Float(StringId),
}

/// No receiver value, address, slot generation or frame-specific permission.
#[derive(Clone, Debug)]
pub(in crate::interpreter) struct Plan {
    pub target: FunctionId,
    pub entry: Entry,
    pub registers: u16,
    pub resume: u32,
    pub receiver: Reg,
    pub args: RegRange,
    pub dst: Reg,
    pub witnesses: Maybe<Arc<[TypeRef]>>,
}

impl Plan {
    /// Shape alone cannot authorize reentry. Check all live conditions at
    /// the actual call, including the current frame, ABI and receiver.
    #[inline]
    pub(in crate::interpreter) fn can_repeat(&self) -> bool {
        matches!(self.entry, Entry::Bound { shape: Receiver::Mutable, unary: true })
            && self.args.count == 0 && self.witnesses.is_none()
    }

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

    /// Monomorphic site-level lookup for generic `BindMethodReceiver { Generic(pid) } + CallM`
    /// where the caller's live frame witness maps `pid` to a concrete `TypeId`.
    #[inline]
    pub(in crate::interpreter) fn generic_prefix(
        &self,
        module: &Arc<VbcModule>,
        key: Site,
        resolve_concrete: impl FnOnce(crate::types::TypeParamId) -> Maybe<crate::types::TypeId>,
    ) -> Maybe<Plan> {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        let (site, pid, cid, plan) = self.generic_prefixes.get(key.slot())?.as_ref()?;
        if *site != key {
            return None;
        }
        (resolve_concrete(*pid) == Some(*cid)).then(|| plan.clone())
    }

    pub(in crate::interpreter) fn record_generic_prefix(
        &mut self,
        module: &Arc<VbcModule>,
        key: Site,
        pid: crate::types::TypeParamId,
        cid: crate::types::TypeId,
        plan: Plan,
    ) {
        self.prepare(module);
        if self.generic_prefixes.is_empty() {
            self.generic_prefixes.resize(SLOTS, None);
        }
        self.generic_prefixes[key.slot()] = Some((key, pid, cid, plan));
    }
}
