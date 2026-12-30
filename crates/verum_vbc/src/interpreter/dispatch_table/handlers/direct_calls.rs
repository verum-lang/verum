//! Exact, immutable direct Call and CallG operands. Never store a register address,
//! caller base, argument value, or proof about an active frame.
use crate::instruction::{Reg, RegRange};
use crate::interpreter::InterpreterState;
use crate::interpreter::stack::ConcreteArguments;
use crate::{FunctionId, TypeRef, VbcModule};
use std::sync::{Arc, Weak};
use verum_common::{List, Maybe};

/// The PC points at the first operand, after the opcode. A length-prefixed
/// instruction cannot reuse a decode made under a different byte limit.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Site {
    caller: FunctionId,
    pc: u32,
    limit: u32,
}

#[derive(Clone, Copy)]
pub(super) struct Body {
    pub target: FunctionId,
    pub resume: u32,
    pub dst: Reg,
    pub registers: u16,
    pub args: RegRange,
}

// Opcode, destination, target, first argument, count. Two valid Calls
// cannot start in the same group. The exact key is still authoritative,
// including for a malformed stream or a shorter operand envelope.
const MIN_CALL_BYTES: usize = 5;
// Two bounded u16 tables and a dense list of reached calls. Do not size a
// cache by all functions or by an unbounded bytecode length. Exhaustion
// only prevents new admissions, never dispatch or use of existing plans.
const MAX_WORDS: usize = u16::MAX as usize;
const MAX_BODIES: usize = 8192;

fn extend_table(table: &mut List<u16>, length: usize) {
    if length > table.capacity() {
        table.reserve_exact(length.next_power_of_two() - table.len());
    }
    table.resize(length, 0);
}

#[derive(Default)]
pub(in crate::interpreter) struct Sites {
    // Weak keeps an old address from being recycled, including on make_mut.
    owner: Weak<VbcModule>,
    // Both indices are one-based, with zero for an unvisited slot.
    callers: List<u16>,
    slots: List<u16>,
    bodies: List<(Site, Body)>,
    generics: List<Maybe<GenericBody>>,
}

impl Sites {
    #[inline]
    pub(super) fn current(state: &mut InterpreterState) -> Maybe<Site> {
        if state.direct_calls.owner.as_ptr() != Arc::as_ptr(&state.module) {
            state.direct_calls.owner = Arc::downgrade(&state.module);
            state.direct_calls.callers.clear();
            state.direct_calls.slots.clear();
            state.direct_calls.bodies.clear();
            state.direct_calls.generics.clear();
            // A different image may give this same FunctionId a wrapper name.
            state.intercept_verdicts.clear();
        }
        state.call_stack.current().map(|frame| Site {
            caller: frame.function,
            pc: frame.pc,
            limit: frame.operand_end,
        })
    }

    #[inline]
    pub(super) fn lookup(&self, site: Site) -> Maybe<Body> {
        let base = self.callers.get(site.caller.0 as usize)?.checked_sub(1)?;
        let index = usize::from(base) + site.pc as usize / MIN_CALL_BYTES;
        let ordinal = self.slots.get(index)?.checked_sub(1)?;
        let &(saved, body) = self.bodies.get(usize::from(ordinal))?;
        (saved == site).then_some(body)
    }

    /// A last-use proof may cross a plain Call only if this exact site
    /// already entered an ordinary frame (or was verified as a non-intercepted
    /// direct native call in the active image's baseline JIT cache). A target ID
    /// or a prior invocation in a different image cannot rule out implicit
    /// intercept arguments. Match handle_call without warming a site or changing
    /// its verdict.
    pub(in crate::interpreter) fn reads_only_arguments(
        state: &InterpreterState,
        caller: FunctionId,
        operand_pc: u16,
    ) -> bool {
        Self::plain_body(state, caller, operand_pc).is_some()
            || state.baseline_jit_verified_call_site(caller, operand_pc)
    }

    #[inline]
    pub(super) fn plain_body(
        state: &InterpreterState,
        caller: FunctionId,
        operand_pc: u16,
    ) -> Maybe<Body> {
        let sites = &state.direct_calls;
        if sites.owner.as_ptr() != Arc::as_ptr(&state.module)
            || crate::interpreter::env_flags::is_set(
                crate::interpreter::env_flags::Flag::TraceCalls,
            )
        {
            return None;
        }
        let body = sites.lookup(Site {
            caller,
            pc: u32::from(operand_pc),
            limit: u32::MAX,
        })?;
        (state.intercept_verdicts.get(body.target.0 as usize) == Some(&super::calls::IV_NONE))
            .then_some(body)
    }

    pub(super) fn remember(&mut self, module: &VbcModule, site: Site, body: Body) {
        let caller = site.caller.0 as usize;
        if caller >= MAX_WORDS || self.bodies.len() >= MAX_BODIES {
            return;
        }
        let Some(function) = module.get_function(site.caller) else {
            return;
        };
        if site.pc >= function.bytecode_length {
            return;
        }
        let mut base = self.callers.get(caller).copied().unwrap_or(0);
        if base == 0 {
            let words = function.bytecode_length as usize / MIN_CALL_BYTES + 1;
            let end = self.slots.len() + words;
            if end > MAX_WORDS {
                return;
            }
            if caller >= self.callers.len() {
                extend_table(&mut self.callers, caller + 1);
            }
            base = (self.slots.len() + 1) as u16;
            self.callers[caller] = base;
            extend_table(&mut self.slots, end);
        }
        let index = usize::from(base - 1) + site.pc as usize / MIN_CALL_BYTES;
        if self.slots[index] == 0 {
            self.bodies.push((site, body));
            self.slots[index] = self.bodies.len() as u16;
        }
    }
}

// CallG can forward a caller's binders. A PC alone would silently carry
// arguments between instantiations. Compare the entire ordered environment,
// distinguishing no binding from an explicitly empty frame. Large and
// structured inputs always use the substituter, without hashing type trees.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct GenericSite {
    site: Site,
    bindings: Maybe<ConcreteArguments>,
}

struct GenericBody {
    key: GenericSite,
    body: Body,
    // A direct monomorphic CallG does not install a witness table.
    witnesses: Maybe<Arc<[TypeRef]>>,
}

// Bound both the number of sites and the size of each admitted table.
// No plan retains a recursive type or borrows a caller's storage.
const GENERIC_SLOTS: usize = 256;

impl GenericSite {
    /// A plain terminal frame never inherits witnesses from its caller.
    /// Match the exact ordinary selection, including the callee's binding.
    #[inline]
    pub(super) fn selected_scalar(
        state: &InterpreterState,
        caller: FunctionId,
        operand_pc: u16,
        witness: crate::types::TypeId,
    ) -> Maybe<Body> {
        let sites = &state.direct_calls;
        if sites.owner.as_ptr() != Arc::as_ptr(&state.module)
            || crate::interpreter::env_flags::is_set(
                crate::interpreter::env_flags::Flag::TraceCalls,
            )
        {
            return None;
        }
        let key = Self {
            site: Site {
                caller,
                pc: u32::from(operand_pc),
                limit: u32::MAX,
            },
            bindings: None,
        };
        let cached = sites.generics.get(key.slot())?.as_ref()?;
        (cached.key == key && cached.witnesses.as_deref()? == [TypeRef::Concrete(witness)])
            .then_some(cached.body)
    }

    #[inline]
    pub(super) fn current(state: &mut InterpreterState) -> Maybe<Self> {
        let site = Sites::current(state)?;
        let bindings = match state.call_stack.current_generic_witnesses() {
            None => None,
            Some(args) => Some(ConcreteArguments::from_witnesses(args)?),
        };
        Some(Self { site, bindings })
    }

    #[inline]
    fn slot(self) -> usize {
        let pc = self.site.pc ^ self.site.caller.0.wrapping_mul(0x9e37_79b9);
        (pc ^ (pc >> 16)) as usize & (GENERIC_SLOTS - 1)
    }

    #[inline]
    pub(super) fn lookup(self, sites: &Sites) -> Maybe<(Body, Maybe<Arc<[TypeRef]>>)> {
        let cached = sites.generics.get(self.slot())?.as_ref()?;
        (cached.key == self).then(|| (cached.body, cached.witnesses.clone()))
    }

    pub(super) fn remember(self, sites: &mut Sites, body: Body, witnesses: Maybe<Arc<[TypeRef]>>) {
        if sites.generics.is_empty() {
            sites.generics.resize_with(GENERIC_SLOTS, || None);
        }
        sites.generics[self.slot()] = Some(GenericBody {
            key: self,
            body,
            witnesses,
        });
    }
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/direct_calls.rs"]
mod tests;
