//! Successful, closed CallClosureTyped contracts in one immutable image.
//! No type trees, strong image handles, environments or witnesses are retained.
use super::bytecode_io::read_type_ref;
use crate::interpreter::{InterpreterError, InterpreterResult, InterpreterState};
use crate::{FunctionId, TypeRef, Value, VbcModule};
use std::borrow::Cow;
use std::sync::{Arc, Weak};
use verum_common::{List, Maybe};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Site {
    caller: FunctionId,
    start: u32,
    limit: u32,
    arity: u8,
}

#[derive(Clone, Copy)]
struct Entry {
    site: Site,
    resume: u32,
    target: FunctionId,
    captures: u16,
}

const CAPACITY: usize = 8;

/// FIFO eviction on successful admission only. Hits never move entries.
pub(in crate::interpreter) struct Plan {
    owner: Weak<VbcModule>,
    entries: [Entry; CAPACITY],
    used: u8,
    next: u8,
}

impl Plan {
    fn checked(&self) -> &[Entry] {
        &self.entries[..usize::from(self.used)]
    }
}

fn builtin(ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Concrete(id) if id.is_builtin())
}

impl Site {
    /// Called only after the complete declaration and activation checks.
    /// The resolver checked slot identity, capture arity and lexical arity.
    pub(super) fn remember(
        self,
        state: &mut InterpreterState,
        target: FunctionId,
        captures: usize,
    ) {
        let Some(function) = state.module.get_function(target) else {
            return;
        };
        if !function.type_params.is_empty()
            || function.invocation_type_params != 0
            || !function.semantic_return.as_ref().is_some_and(builtin)
            || !function.semantic_parameter_types().is_some_and(|params| {
                params
                    .iter()
                    .skip(usize::from(function.closure_capture_count.is_some()))
                    .all(|ty| ty.as_ref().is_some_and(builtin))
            })
        {
            return;
        }
        let Ok(captures) = u16::try_from(captures) else {
            return;
        };
        let entry = Entry {
            site: self,
            resume: state.pc(),
            target,
            captures,
        };
        let plan = state.typed_call.get_or_insert_with(|| {
            Box::new(Plan {
                owner: Arc::downgrade(&state.module),
                entries: [entry; CAPACITY],
                used: 0,
                next: 0,
            })
        });
        plan.entries[usize::from(plan.next)] = entry;
        plan.used = (plan.used + 1).min(CAPACITY as u8);
        plan.next = (plan.next + 1) % CAPACITY as u8;
    }
}

pub(super) enum Operand {
    Decoded(TypeRef, Maybe<Site>),
    Prepared(Site, FunctionId, usize),
}

impl Operand {
    pub(super) fn read(state: &mut InterpreterState, arity: u8) -> InterpreterResult<Self> {
        // The function slot fixes the byte slice. Also compare the instruction
        // envelope, so a shorter bound cannot inherit a previous successful read.
        let site = state.call_stack.current().map(|frame| Site {
            caller: frame.function,
            start: frame.pc,
            limit: frame.operand_end,
            arity,
        });
        if let Some(plan) = &state.typed_call {
            if plan.owner.as_ptr() != Arc::as_ptr(&state.module) {
                state.typed_call = None;
            } else if let Some(site) = site
                && let Some(entry) = plan.checked().iter().find(|e| e.site == site)
            {
                state.call_stack.set_pc(entry.resume);
                return Ok(Self::Prepared(
                    site,
                    entry.target,
                    usize::from(entry.captures),
                ));
            }
        }
        let raw = read_type_ref(state)?;
        let generic = raw.is_generic();
        let signature = if generic {
            state.resolve_generic_witness(&raw)?
        } else {
            raw
        };
        let eligible = match &signature {
            TypeRef::Function {
                params,
                return_type,
                contexts,
                ..
            } if params.len() == usize::from(arity) => {
                !generic
                    && contexts.is_empty()
                    && params.len() <= 8
                    && builtin(return_type)
                    && params.iter().all(builtin)
            }
            _ => {
                return Err(InterpreterError::InvalidOperand {
                    message: "typed closure call argument count mismatch".into(),
                });
            }
        };
        Ok(Self::Decoded(signature, site.filter(|_| eligible)))
    }

    /// Only after register checks. On a changed producer the operand is
    /// known to be closed and well formed, but the contract must be resolved
    /// anew. Read it from the same bounded bytes rather than retaining a tree.
    pub(super) fn activate(
        self,
        state: &mut InterpreterState,
        value: Value,
    ) -> InterpreterResult<(List<TypeRef>, Maybe<Site>)> {
        let (signature, candidate) = match self {
            Self::Decoded(signature, site) => (signature, site),
            Self::Prepared(site, target, captures) => {
                if let Some(actual) = state.heap.monomorphic_call_target(value)?
                    && (actual == (target, captures)
                        || state.typed_call.as_ref().is_some_and(|p| {
                            p.checked().iter().any(|e| {
                                e.site == site && actual == (e.target, usize::from(e.captures))
                            })
                        }))
                {
                    return Ok((List::new(), None));
                }
                state.set_pc(site.start);
                (read_type_ref(state)?, Some(site))
            }
        };
        let args =
            state
                .heap
                .validate_callable_call(&state.module, value, Cow::Owned(signature))?;
        Ok((args, candidate))
    }
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/typed_calls.rs"]
mod tests;
