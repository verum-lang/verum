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
use verum_common::List;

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

/// Function-relative coordinates for variable-length instructions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StepSite {
    /// Index after relocation, starting at zero.
    pub ordinal: usize,
    /// Byte offset from the start of the function on the wire.
    pub byte_offset: usize,
}

/// First missing fact in the private-result proof. A refusal keeps
/// ordinary execution intact. It does not imply a malformed program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StepRefusal {
    /// The linked image does not contain this function.
    MissingFunction(FunctionId),
    /// The caller may suspend or use captured storage.
    UnsupportedCaller,
    /// The producer requires specialization or non-ordinary dispatch.
    UnsupportedProducer,
    /// The declared body is out of bounds or exceeds the wire budget.
    WireUnavailable(FunctionId),
    /// The number of instructions exceeds the proof budget.
    BodyLimit(FunctionId),
    /// A complete instruction could not be decoded.
    Decode(FunctionId, StepSite),
    /// Re-encoding disagrees with the bytes at this site.
    NonCanonical(FunctionId, StepSite),
    /// The branch displacements cannot be resolved in this body.
    Relocation(FunctionId),
    /// The cached instructions disagree with the linked body.
    StaleBody(FunctionId),
    /// The nominated ordinal does not select a method call.
    ExpectedMethod,
    /// The result would overwrite an input slot.
    ParameterSlot(Reg),
    /// Binding, producer freshness or the paired consumers were not established.
    UnprovenProducerOrEdges,
    /// A continuation does not identify an instruction in the caller.
    InvalidContinuation,
    /// A receiver binding is not immediately followed by its method.
    OrphanReceiver(StepSite),
    /// Operands or control flow are outside the verified instruction subset.
    UnknownRegisterFlow(StepSite),
    /// An address or receiver could alias the result, even across loop turns.
    SlotAlias(StepSite),
    /// A branch targets an instruction outside the function.
    BranchTarget(StepSite),
    /// Another edge could enter the middle of the transfer.
    ExtraEntry(StepSite),
    /// The previous result can be read before being overwritten.
    ReadAfterTransfer(StepSite),
    /// A later call may observe implicit inputs before the next definition.
    ImplicitCallOperands(StepSite),
}

use StepRefusal as Refusal;

const MAX_BODY: usize = 2048;

/// Decode once with exact wire addresses. Reject non-canonical operands
/// before relocation and require any cached instruction stream to agree.
fn linked(
    module: &VbcModule,
    f: &FunctionDescriptor,
) -> Result<(List<I>, List<usize>), StepRefusal> {
    let raw = ownership::wire(module, f).ok_or(Refusal::WireUnavailable(f.id))?;
    let mut code = List::new();
    let mut offsets = List::new();
    let mut scratch = Default::default();
    let mut pc = 0;
    while pc < raw.len() {
        if code.len() == MAX_BODY {
            return Err(Refusal::BodyLimit(f.id));
        }
        let at = pc;
        let site = StepSite {
            ordinal: code.len(),
            byte_offset: at,
        };
        let op = decode_instruction(raw, &mut pc).map_err(|_| Refusal::Decode(f.id, site))?;
        encode_instruction(&op, &mut scratch);
        if pc <= at || raw.get(at..pc) != Some(scratch.as_slice()) {
            return Err(Refusal::NonCanonical(f.id, site));
        }
        scratch.clear();
        code.push(op);
        offsets.push(at);
    }
    offsets.push(pc);
    resolve_control_targets(&mut code, &offsets).map_err(|_| Refusal::Relocation(f.id))?;
    if f.instructions
        .as_deref()
        .is_some_and(|stored| stored != code.as_slice())
    {
        return Err(Refusal::StaleBody(f.id));
    }
    Ok((code, offsets))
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
) -> Result<PrivateScalarStep, StepRefusal> {
    let f = module
        .get_function(caller)
        .ok_or(Refusal::MissingFunction(caller))?;
    let callee = module
        .get_function(producer)
        .ok_or(Refusal::MissingFunction(producer))?;
    if f.is_generator || f.closure_capture_count.is_some() {
        return Err(Refusal::UnsupportedCaller);
    }
    if callee.intrinsic_name.is_some()
        || callee.is_generic
        || callee.is_gpu_only
        || callee.invocation_type_params != 0
    {
        return Err(Refusal::UnsupportedProducer);
    }
    let (ops, offsets) = linked(module, f)?;
    let I::CallM { dst: result, .. } = *ops.get(call_ordinal).ok_or(Refusal::ExpectedMethod)?
    else {
        return Err(Refusal::ExpectedMethod);
    };
    if usize::from(result.0) < f.params.len() {
        return Err(Refusal::ParameterSlot(result));
    }
    linked(module, callee)?;
    let edges = ownership::certify(
        module,
        caller,
        offsets[call_ordinal + 1] as u32,
        producer,
        None,
    )
    .ok_or(Refusal::UnprovenProducerOrEdges)?;
    let none_branch = call_ordinal + 2;
    let projection = call_ordinal + 3;
    let none = offsets
        .binary_search(&(edges.none_target as usize))
        .map_err(|_| Refusal::InvalidContinuation)?;
    if offsets.get(projection + 1).copied() != Some(edges.after_projection as usize) {
        return Err(Refusal::InvalidContinuation);
    }

    // Calls may borrow their receiver slot implicitly. A borrow from any
    // iteration can observe a later assignment, including one on a back edge.
    // Ban alias formation even outside the suffix under consideration.
    let mut flow = List::with_capacity(ops.len());
    let mut pending = List::new();
    pending.push(projection + 1);
    pending.push(none);
    let site = |ordinal| StepSite {
        ordinal,
        byte_offset: offsets[ordinal],
    };
    for (at, op) in ops.iter().enumerate() {
        // Ordinal displacements are relative to the instruction itself.
        let flow_op = if matches!(op, I::BindMethodReceiver { .. }) {
            if !matches!(ops.get(at + 1), Some(I::CallM { .. })) {
                return Err(Refusal::OrphanReceiver(site(at)));
            }
            &I::Nop
        } else {
            op
        };
        let step = Step::decode(at, at, flow_op, f.register_count, Vocabulary::Iteration)
            .ok_or_else(|| Refusal::UnknownRegisterFlow(site(at)))?;
        if step.borrow == Some(result) || step.receiver == Some(result) {
            return Err(Refusal::SlotAlias(site(at)));
        }
        if let Some(to) = step.target {
            if to >= ops.len() {
                return Err(Refusal::BranchTarget(site(at)));
            }
            if (call_ordinal..=projection).contains(&to) {
                return Err(Refusal::ExtraEntry(site(at)));
            }
            // An exception can escape before its destination was written.
            // Check every handler independently with the original slot live.
            if step.handler {
                pending.push(to);
            }
        }
        flow.push(step);
    }
    if let Some(at) = Step::invalid_witness(flow.as_slice()) {
        return Err(Refusal::UnknownRegisterFlow(site(at)));
    }
    let mut seen = verum_common::List::with_capacity(ops.len());
    seen.resize(ops.len(), false);
    while let Some(pc) = pending.pop() {
        if std::mem::replace(seen.get_mut(pc).ok_or(Refusal::InvalidContinuation)?, true) {
            continue;
        }
        let step = &flow[pc];
        if step.reads_explicitly(result) {
            return Err(Refusal::ReadAfterTransfer(site(pc)));
        }
        // Only the proven call can overwrite this slot via a method before
        // its old value is dead. Other calls can observe implicit operands.
        if step.args.is_some() && pc != call_ordinal {
            return Err(Refusal::ImplicitCallOperands(site(pc)));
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
    Ok(PrivateScalarStep {
        none_branch,
        projection,
        result,
    })
}
