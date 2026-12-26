//! Exact, immutable ordinary Call operands. Never store a register address,
//! caller base, argument value, or proof about an active frame.
use crate::instruction::{Reg, RegRange};
use crate::interpreter::InterpreterState;
use crate::{FunctionId, VbcModule};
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
}

impl Sites {
    #[inline]
    pub(super) fn current(state: &mut InterpreterState) -> Maybe<Site> {
        if state.direct_calls.owner.as_ptr() != Arc::as_ptr(&state.module) {
            state.direct_calls.owner = Arc::downgrade(&state.module);
            state.direct_calls.callers.clear();
            state.direct_calls.slots.clear();
            state.direct_calls.bodies.clear();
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

#[cfg(test)]
#[path = "../../../../tests/interpreter/direct_calls.rs"]
mod tests;
