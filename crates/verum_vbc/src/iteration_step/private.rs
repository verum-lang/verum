//! Proof over the linked image. No optimizer state or cached virtual
//! register annotation can grant ownership of a step result.
use super::{
    flow::{Step, Vocabulary},
    ownership,
};
use crate::{
    bytecode::{decode_instruction, encode_instruction, resolve_control_targets},
    instruction::{Instruction as I, Reg},
    module::{FunctionDescriptor, FunctionId, VbcModule},
};
use verum_common::{List, Maybe};

/// Instruction ordinals in the exact caller checked by [private_scalar_step].
/// These are candidate consumption points. A backend still has to establish
/// its own selected callee, materialization and matching control flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrivateScalarStep {
    /// Only the taken edge of this branch consumes an empty result.
    pub none_branch: usize,
    /// Consume the present result after this projection succeeds.
    pub projection: usize,
    /// Original result register. Never release its payload by this proof.
    pub result: Reg,
}

const MAX_BODY: usize = 2048;

/// Decode once with exact wire addresses. Reject non-canonical operands
/// before relocation and require any cached instruction stream to agree.
fn linked(module: &VbcModule, f: &FunctionDescriptor) -> Maybe<(List<I>, List<usize>)> {
    let raw = ownership::wire(module, f)?;
    let mut code = List::new();
    let mut offsets = List::new();
    let mut scratch = Default::default();
    let mut pc = 0;
    while pc < raw.len() {
        if code.len() == MAX_BODY {
            return None;
        }
        let at = pc;
        let op = decode_instruction(raw, &mut pc).ok()?;
        encode_instruction(&op, &mut scratch);
        if pc <= at || raw.get(at..pc)? != scratch.as_slice() {
            return None;
        }
        scratch.clear();
        code.push(op);
        offsets.push(at);
    }
    offsets.push(pc);
    resolve_control_targets(&mut code, &offsets).ok()?;
    if f.instructions
        .as_deref()
        .is_some_and(|stored| stored != code.as_slice())
    {
        return None;
    }
    Some((code, offsets))
}

/// Check both continuations of a scalar iterator step in a validated image.
/// The caller may reuse the register once the first write kills its old
/// value. A hidden borrow, an unknown instruction or an extra entry into
/// the projection sequence invalidates that conclusion.
pub fn private_scalar_step(
    module: &VbcModule,
    caller: FunctionId,
    call_ordinal: usize,
    producer: FunctionId,
) -> Maybe<PrivateScalarStep> {
    let f = module.get_function(caller)?;
    let callee = module.get_function(producer)?;
    if f.is_generator
        || f.closure_capture_count.is_some()
        || callee.intrinsic_name.is_some()
        || callee.is_generic
        || callee.is_gpu_only
        || callee.invocation_type_params != 0
    {
        return None;
    }
    let (ops, offsets) = linked(module, f)?;
    let I::CallM { dst: result, .. } = *ops.get(call_ordinal)? else {
        return None;
    };
    if usize::from(result.0) < f.params.len() {
        return None;
    }
    linked(module, callee)?;
    let edges = ownership::certify(
        module,
        caller,
        offsets[call_ordinal + 1] as u32,
        producer,
        None,
    )?;
    let none_branch = call_ordinal + 2;
    let projection = call_ordinal + 3;
    let none = offsets.binary_search(&(edges.none_target as usize)).ok()?;
    if *offsets.get(projection + 1)? != edges.after_projection as usize {
        return None;
    }

    // Calls may borrow their receiver slot implicitly. A borrow from any
    // iteration can observe a later assignment, including one on a back edge.
    // Ban alias formation even outside the suffix under consideration.
    let mut flow = List::with_capacity(ops.len());
    let mut pending = List::new();
    pending.push(projection + 1);
    pending.push(none);
    for (at, op) in ops.iter().enumerate() {
        // Ordinal displacements are relative to the instruction itself.
        let step = if matches!(op, I::BindMethodReceiver { .. }) {
            if !matches!(ops.get(at + 1), Some(I::CallM { .. })) {
                return None;
            }
            Step::decode(at, at, &I::Nop, f.register_count, Vocabulary::Iteration)?
        } else {
            Step::decode(at, at, op, f.register_count, Vocabulary::Iteration)?
        };
        if step.borrow == Some(result) || step.receiver == Some(result) {
            return None;
        }
        if let Some(to) = step.target {
            if to >= ops.len() || (call_ordinal..=projection).contains(&to) {
                return None;
            }
            // An exception can escape before its destination was written.
            // Check every handler independently with the original slot live.
            if step.handler {
                pending.push(to);
            }
        }
        flow.push(step);
    }
    let mut seen = verum_common::List::with_capacity(ops.len());
    seen.resize(ops.len(), false);
    while let Some(pc) = pending.pop() {
        if std::mem::replace(seen.get_mut(pc)?, true) {
            continue;
        }
        let step = &flow[pc];
        if step.reads_explicitly(result) {
            return None;
        }
        // Only the proven call can overwrite this slot via a method before
        // its old value is dead. Other calls can observe implicit operands.
        if step.args.is_some() && pc != call_ordinal {
            return None;
        }
        if step.writes == Some(result) {
            continue;
        }
        if let Some(to) = step.target {
            pending.push(to);
        }
        if step.fallthrough {
            pending.push(pc + 1);
        }
    }
    Some(PrivateScalarStep {
        none_branch,
        projection,
        result,
    })
}
