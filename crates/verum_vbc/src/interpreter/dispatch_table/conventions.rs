//! Immutable declaration checks and parameter layouts for one linked image.
use super::{FunctionId, InterpreterError, InterpreterResult, InterpreterState, Reg};
use crate::module::{FunctionDescriptor, VbcModule};
use crate::parameter_convention::ParameterConvention;
use crate::types::{Mutability, TypeRef};
use std::sync::{Arc, Weak};
use verum_common::{List, Map, Maybe, Text};

#[derive(Clone, Copy, Debug)]
struct Plan {
    convention: ParameterConvention,
    has_references: bool,
}

#[derive(Debug, Default)]
pub(in crate::interpreter) struct Conventions {
    // A weak owner prevents address reuse, including after Arc::make_mut,
    // without retaining a replaced image or storing descriptor pointers.
    owner: Weak<VbcModule>,
    // Index by the dispatched slot, never by an untrusted descriptor's id.
    plans: List<Maybe<Plan>>,
    references: Map<FunctionId, List<u16>>,
    #[cfg(test)]
    prepared: usize,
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
        self.plans = List::from_elem(None, module.functions.len());
        self.references = Map::new();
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
        let mut slots = List::new();
        for index in 0..end {
            if matches!(parameter_type(function, index), TypeRef::Reference { .. }) {
                slots.push(index as u16);
            }
        }
        let plan = Plan {
            convention,
            has_references: !slots.is_empty(),
        };
        if plan.has_references {
            self.references.insert(id, slots);
        }
        self.plans[id.0 as usize] = Some(plan);
        #[cfg(test)]
        {
            self.prepared += 1;
        }
        Ok(plan)
    }

    #[inline]
    fn validate(
        &mut self,
        module: &Arc<VbcModule>,
        caller: Maybe<FunctionId>,
        callee: FunctionId,
    ) -> InterpreterResult<Plan> {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            self.install(module);
        }
        // Preserve lookup and rejection order: missing callee, missing
        // caller, invalid caller body, invalid callee body, incompatible ABI.
        let to = *self
            .plans
            .get(callee.0 as usize)
            .ok_or(InterpreterError::FunctionNotFound(callee))?;
        let from = match caller {
            Some(id) => Some((
                id,
                match self.plans.get(id.0 as usize) {
                    Some(Some(plan)) => *plan,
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
    if plan.has_references {
        let callee = &state.module.functions[frame.function.0 as usize];
        let captures = callee.closure_capture_count.unwrap_or(0);
        let references = state
            .conventions
            .references
            .get(&frame.function)
            .expect("prepared reference slots");
        for &index in references {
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
            let grant = state.heap.typed_array_referent(
                argument,
                id,
                *mutability == Mutability::Mutable,
            )?;
            state.registers.set(frame.reg_base, Reg(slot), grant);
        }
    }
    state
        .call_stack
        .current_mut()
        .expect("validated current frame")
        .parameter_convention_checked = true;
    Ok(())
}

#[cfg(test)]
#[path = "../../../tests/interpreter/conventions.rs"]
mod tests;
