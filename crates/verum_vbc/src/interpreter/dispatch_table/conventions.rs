//! Immutable declaration checks and parameter layouts for one linked image.
use super::{FunctionId, InterpreterError, InterpreterResult, InterpreterState, Reg};
use crate::module::{FunctionDescriptor, VbcModule};
use crate::parameter_convention::ParameterConvention;
use crate::types::{Mutability, TypeRef};
use std::sync::{Arc, Weak};
use verum_common::{List, Map, Maybe, Text};

/// Only describes the first ABI parameter. In particular an unnamed legacy
/// parameter gets a receiver at ordinary entry, but cannot request a borrow
/// or establish an explicitly named receiver for static method resolution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::interpreter) enum Receiver {
    Absent,
    Unnamed,
    Other,
    Value,
    Shared,
    Mutable,
}

impl Receiver {
    fn classify(module: &VbcModule, function: &FunctionDescriptor) -> Self {
        let Some(first) = function.params.first() else {
            return Self::Absent;
        };
        match module.get_string(first.name) {
            None => Self::Unnamed,
            Some("self") => match &first.type_ref {
                TypeRef::Reference {
                    mutability: Mutability::Mutable,
                    ..
                } => Self::Mutable,
                TypeRef::Reference { .. } => Self::Shared,
                _ => Self::Value,
            },
            Some(_) => Self::Other,
        }
    }

    pub(super) fn named(self) -> bool {
        matches!(self, Self::Value | Self::Shared | Self::Mutable)
    }

    pub(super) fn takes_receiver(self) -> bool {
        self == Self::Unnamed || self.named()
    }
}

// Calls select a receiver before pushing the frame. Checking the declaration
// at selection would change error precedence, so the two facts have independent
// readiness in one slot belonging to this image.
#[derive(Clone, Copy, Debug, Default)]
struct Slot {
    receiver: Maybe<Receiver>,
    plan: Maybe<Plan>,
}

#[derive(Clone, Copy, Debug)]
struct Plan {
    convention: ParameterConvention,
    // Low seven positions inline. Only wider reference layouts need a tail.
    references: u8,
}

const TAIL: u8 = 1 << 7;

#[derive(Debug, Default)]
pub(in crate::interpreter) struct Conventions {
    // A weak owner prevents address reuse, including after Arc::make_mut,
    // without retaining a replaced image or storing descriptor pointers.
    owner: Weak<VbcModule>,
    // Index by the dispatched slot, never by an untrusted descriptor's id.
    plans: List<Slot>,
    // A single wide signature can live at the end of a large image. Keep
    // only those tails and never consult the map for the inline mask.
    references: Map<FunctionId, Box<[u16]>>,
    #[cfg(test)]
    prepared: usize,
    #[cfg(test)]
    classified: usize,
}

fn parameter_type(function: &FunctionDescriptor, index: usize) -> &TypeRef {
    function
        .semantic_parameter_types()
        .and_then(|types| types[index].as_ref())
        .unwrap_or(&function.params[index].type_ref)
}

fn invalid(message: Text) -> InterpreterError {
    InterpreterError::InvalidBytecode {
        pc: 0,
        message: message.into_string(),
    }
}

impl Conventions {
    #[cold]
    fn install(&mut self, module: &Arc<VbcModule>) {
        self.owner = Arc::downgrade(module);
        self.plans = List::from_elem(Slot::default(), module.functions.len());
        self.references = Map::new();
    }

    #[inline]
    fn bind(&mut self, module: &Arc<VbcModule>) {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            self.install(module);
        }
    }

    #[inline]
    pub(super) fn receiver(
        &mut self,
        module: &Arc<VbcModule>,
        target: FunctionId,
    ) -> Maybe<Receiver> {
        self.bind(module);
        let slot = self.plans.get_mut(target.0 as usize)?;
        if let Some(receiver) = slot.receiver {
            return Some(receiver);
        }
        let receiver = Receiver::classify(module, module.get_function(target)?);
        slot.receiver = Some(receiver);
        #[cfg(test)]
        {
            self.classified += 1;
        }
        Some(receiver)
    }

    #[inline]
    fn reference_slots(&self, id: FunctionId, mask: u8) -> impl Iterator<Item = u16> + '_ {
        let mut bits = mask & !TAIL;
        let inline = std::iter::from_fn(move || {
            if bits == 0 {
                return None;
            }
            let next = bits.trailing_zeros() as u16;
            bits &= bits - 1;
            Some(next)
        });
        let tail = if mask & TAIL != 0 {
            self.references
                .get(&id)
                .map(AsRef::as_ref)
                .expect("prepared reference tail")
        } else {
            &[]
        };
        inline.chain(tail.iter().copied())
    }

    #[cold]
    fn prepare(&mut self, module: &VbcModule, id: FunctionId) -> InterpreterResult<Plan> {
        let function = module
            .get_function(id)
            .ok_or(InterpreterError::FunctionNotFound(id))?;
        let convention = ParameterConvention::checked(function).map_err(invalid)?;
        let captures = function.closure_capture_count.unwrap_or(0);
        // Frame windows have u16 lengths. The *actual* window may be
        // smaller, so truncate again at entry before touching any value.
        let end = function.params.len().min(usize::from(u16::MAX - captures));
        let mut references = 0;
        let mut tail = List::new();
        for index in 0..end {
            if matches!(parameter_type(function, index), TypeRef::Reference { .. }) {
                if index < TAIL.trailing_zeros() as usize {
                    references |= 1 << index;
                } else {
                    references |= TAIL;
                    tail.push(index as u16);
                }
            }
        }
        let slot = id.0 as usize;
        if !tail.is_empty() {
            self.references.insert(id, tail.into_boxed_slice());
        }
        let plan = Plan {
            convention,
            references,
        };
        self.plans[slot].plan = Some(plan);
        #[cfg(test)]
        {
            self.prepared += 1;
        }
        Ok(plan)
    }

    /// A prepared scalar call can omit its frame only if both exact
    /// declarations passed normal validation in this image. On a miss let
    /// frame entry own the error, including its PC and stack depth.
    #[inline]
    pub(super) fn checked_value_edge(
        &self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
        callee: FunctionId,
    ) -> bool {
        self.checked_edge(module, caller, callee, 0)
    }

    /// Only the declaration evidence. The argument must be a freshly
    /// constructed register borrow, never a forwarded packed projection.
    pub(super) fn checked_mutable_edge(
        &self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
        callee: FunctionId,
    ) -> bool {
        self.checked_edge(module, caller, callee, 1)
            && self.plans[callee.0 as usize].receiver == Some(Receiver::Mutable)
    }

    #[inline]
    fn checked_edge(
        &self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
        callee: FunctionId,
        references: u8,
    ) -> bool {
        let plan = |id: FunctionId| self.plans.get(id.0 as usize).and_then(|s| s.plan);
        let (Some(from), Some(to)) = (plan(caller), plan(callee)) else {
            return false;
        };
        self.owner.as_ptr() == Arc::as_ptr(module)
            && to.references == references
            && to.convention.accepts(from.convention)
    }

    #[inline]
    fn validate(
        &mut self,
        module: &Arc<VbcModule>,
        caller: Maybe<FunctionId>,
        callee: FunctionId,
    ) -> InterpreterResult<Plan> {
        self.bind(module);
        // Preserve lookup and rejection order: missing callee, missing
        // caller, invalid caller body, invalid callee body, incompatible ABI.
        let to = self
            .plans
            .get(callee.0 as usize)
            .ok_or(InterpreterError::FunctionNotFound(callee))?
            .plan;
        let from = match caller {
            Some(id) => Some((
                id,
                match self.plans.get(id.0 as usize).and_then(|slot| slot.plan) {
                    Some(plan) => plan,
                    _ => self.prepare(module, id)?,
                },
            )),
            None => None,
        };
        let to = match to {
            Some(plan) => plan,
            None if caller == Some(callee) => from.expect("prepared recursive caller").1,
            None => self.prepare(module, callee)?,
        };
        if let Some((id, from)) = from
            && !to.convention.accepts(from.convention)
        {
            return Err(invalid(module.parameter_mismatch(
                &module.functions[id.0 as usize],
                &module.functions[callee.0 as usize],
            )));
        }
        Ok(to)
    }
}

#[inline]
pub(super) fn validate_frame_parameter_convention(
    state: &mut InterpreterState,
) -> InterpreterResult<()> {
    let Some(frame) = state.call_stack.current() else {
        return Ok(());
    };
    let plan = state.conventions.validate(
        &state.module,
        state.call_stack.parent().map(|parent| parent.function),
        frame.function,
    )?;
    if plan.references != 0 {
        validate_frame_references(state, plan.references)?;
    }
    state
        .call_stack
        .current_mut()
        .expect("validated current frame")
        .parameter_convention_checked = true;
    Ok(())
}

/// Validate a zero-frame direct native call's parameter convention against the
/// caller's contiguous argument slice without pushing a child `CallFrame` (T6607).
/// Returns `false` (falling back to normal frame push) on any convention error or
/// packed-element reference requiring `validate_frame_references` granting.
#[inline]
pub(super) fn check_direct_call_convention(
    state: &mut InterpreterState,
    caller: FunctionId,
    callee: FunctionId,
    caller_base: u32,
    receiver: Option<crate::value::Value>,
    args: crate::instruction::RegRange,
) -> bool {
    let Ok(plan) = state.conventions.validate(&state.module, Some(caller), callee) else {
        return false;
    };
    if plan.references != 0 {
        if receiver.is_some_and(|r| r.projection_id().is_some()) {
            return false;
        }
        for k in 0..u16::from(args.count) {
            let arg = state
                .registers
                .get(caller_base, Reg(args.start.0.saturating_add(k)));
            if arg.projection_id().is_some() {
                return false;
            }
        }
    }
    true
}

// Keep the frame-entry path for value-only calls independent of the
// reference iterator, boxed tails and per-invocation CBGR checks.
#[inline(never)]
fn validate_frame_references(state: &mut InterpreterState, mask: u8) -> InterpreterResult<()> {
    let frame = state.call_stack.current().expect("selected frame");
    let callee = &state.module.functions[frame.function.0 as usize];
    let captures = callee.closure_capture_count.unwrap_or(0);
    for index in state.conventions.reference_slots(frame.function, mask) {
        let slot = captures + index;
        if slot >= frame.reg_count {
            break;
        }
        // The register, projection, active witnesses, layout and rights
        // belong to this invocation. None can be reused across frames.
        let argument = state.registers.get(frame.reg_base, Reg(slot));
        if !state.heap.is_packed_element(argument)? {
            continue;
        }
        let TypeRef::Reference {
            inner, mutability, ..
        } = parameter_type(callee, usize::from(index))
        else {
            unreachable!("prepared reference type")
        };
        let TypeRef::Concrete(id) = state.resolve_generic_witness(inner)? else {
            return Err(InterpreterError::InvalidOperand {
                message: "packed reference requires a concrete scalar type".into(),
            });
        };
        let grant =
            state
                .heap
                .typed_array_referent(argument, id, *mutability == Mutability::Mutable)?;
        state.registers.set(frame.reg_base, Reg(slot), grant);
    }
    Ok(())
}

#[cfg(test)]
#[path = "../../../tests/interpreter/conventions.rs"]
mod tests;
