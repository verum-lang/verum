//! Confine one immutable array argument to an ordinary callee. Check the
//! entire wire, including earlier slot lifetimes, back edges and handlers.
//! No inference from the declared parameter or result type alone.
use super::{
    Body, FunctionId, I, ListPlan, Maybe, Reg, TypeRef, VbcModule, call_guard, decode_instruction,
};
use crate::types::{CbgrTier, Mutability};

// Body::read_with bounds every instruction PC. Store only the edge
// metadata inline. The verified prefix belongs to the whole array plan.
const _: () = assert!(super::super::MAX_BYTES <= u16::MAX as usize);

pub(super) struct Reader {
    pub(super) argument: Reg,
    pub(super) after_cleanup: Maybe<u16>,
    pub(super) caller: FunctionId,
}

// Collect every direct site, including cold paths. Bound methods must
// always resolve to an exact frame. Only the allocating frame has a live
// dispatch guard for the remaining zero-argument calls.
pub(in crate::interpreter::transient::consumer) fn calls<const N: usize>(body: &Body<'_>, guarded: bool) -> Maybe<[u16; N]> {
    let mut sites = [0; N];
    let mut next = sites.iter_mut();
    for step in &body.steps {
        let Some(args) = step.args else { continue };
        if step.receiver.is_none() {
            *next.next()? = (step.pc + 1).try_into().ok()?;
        } else if step.exact_call.is_none() && !(guarded && step.plain_method && args.count == 0) {
            return None;
        }
    }
    Some(sites)
}

pub(super) fn prove(
    module: &VbcModule,
    caller: FunctionId,
    body: &Body<'_>,
    root: Reg,
    after_push: u32,
) -> Maybe<ListPlan> {
    let mut binding = None;
    let mut constructor = None;
    let mut reused = false;
    for (index, step) in body.steps.iter().enumerate() {
        // References name physical slots across writes, even when the
        // preceding value is dead. Keep their exclusion function-wide.
        if step.borrow == Some(root) || step.receiver == Some(root) {
            return None;
        }
        if step.writes != Some(root) && !step.operand(root) {
            continue;
        }
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::NewList { dst, .. } if dst == root && constructor.is_none() => {
                constructor = Some(index);
            }
            _ if constructor.is_none() => reused = true,
            I::ListPush { list, val }
                if list == root && val != root && pc == after_push as usize => {}
            I::Mov { src, dst } if src == root && dst != root && binding.is_none() => {
                binding = Some(dst)
            }
            _ => return None,
        }
    }
    let start = constructor?;
    if reused {
        // Register allocation can reuse a dead temporary as the owner.
        // Only ignore prefix uses unreachable from this definition. Walk
        // every back edge and handler, including cold exception paths.
        let boundary = body.steps[start].pc;
        body.walk(start, None, |step| {
            if step.pc < boundary && (step.writes == Some(root) || step.operand(root)) {
                return None;
            }
            Some(true)
        })?;
    }
    let binding = binding?;
    let mut borrow = None;
    let mut shape = None;
    for (i, step) in body.steps.iter().enumerate() {
        if step.writes != Some(binding) && !step.operand(binding) {
            continue;
        }
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::Mov { src, dst } if src == root && dst == binding => {}
            I::SetE { arr, idx, value } if arr == binding && idx != binding && value != binding => {
            }
            I::GetE { arr, idx, dst } if arr == binding && idx != binding && dst != binding => {}
            I::Ref { src, dst } if src == binding && dst != binding && borrow.is_none() => {
                borrow = Some((i, dst));
            }
            I::DropTyped {
                src,
                type_ref: TypeRef::Array { element, length },
            } if src == binding => {
                let TypeRef::Concrete(id) = *element else {
                    return None;
                };
                if !id.is_numeric() || shape.is_some_and(|s| s != (id, length)) {
                    return None;
                }
                shape = Some((id, length));
            }
            _ => return None,
        }
    }

    // Ref writes a temporary, Mov copies it into the argument window, and
    // Call overwrites the temporary with the result. The only residual
    // reference must still name the consumed binding at physical release.
    let (index, temp) = borrow?;
    // Call kills the temporary only on success. A handler could otherwise
    // keep that loan across the next construction in this frame. One
    // bounded walk seeds every handler, including handlers of handlers.
    // Stop a path at the first definite overwrite. Treat calls as observers
    // even when the operand window does not name the temporary.
    if let Some(handler) = body.steps.iter().find(|step| step.handler) {
        body.walk(handler.target?, None, |step| {
            if step.reads_explicitly(temp) || step.args.is_some() {
                return None;
            }
            Some(step.writes != Some(temp))
        })?;
    }
    let mut pc = body.steps.get(index + 1)?.pc;
    let I::Mov { src, dst: argument } = decode_instruction(body.wire, &mut pc).ok()? else {
        return None;
    };
    let handoff = (pc + 1).try_into().ok()?;
    let I::Call { dst, args, func_id } = decode_instruction(body.wire, &mut pc).ok()? else {
        return None;
    };
    if src != temp
        || dst != temp
        || args.count != 1
        || args.start != argument
        || [root, binding, temp].contains(&argument)
    {
        return None;
    }
    for (i, step) in body.steps.iter().enumerate() {
        if step.borrow == Some(temp)
            || step.receiver == Some(temp)
            || step
                .target
                .is_some_and(|t| t == index + 1 || t == index + 2)
            || (step.operand(argument) && i != index + 2)
            || (step.writes == Some(argument) && i != index + 1)
        {
            return None;
        }
    }
    let callee = module
        .resolve_band_id(func_id)
        .unwrap_or(FunctionId(func_id));
    let f = module.get_function(callee)?;
    let [param] = f.params.as_slice() else {
        return None;
    };
    // The calling convention reads the declaration before ABI erasure.
    // An immutable reference to a fixed array can have an array ABI slot.
    let ty = f
        .semantic_parameter_types()
        .and_then(|params| params[0].as_ref())
        .unwrap_or(&param.type_ref);
    let TypeRef::Reference {
        inner,
        mutability: Mutability::Immutable,
        tier: CbgrTier::Tier0,
    } = ty
    else {
        return None;
    };
    let (id, length) = shape?;
    if !matches!(inner.as_ref(), TypeRef::Array { element, length: n }
        if *n == length && matches!(element.as_ref(), TypeRef::Concrete(t) if *t == id))
    {
        return None;
    }
    let reader = Body::read(module, f)?;
    let mut used = false;
    for step in &reader.steps {
        let input = Reg(0);
        if step.writes == Some(input) {
            return None;
        }
        if step.reads_explicitly(input) {
            let mut pc = step.pc;
            if !matches!(decode_instruction(reader.wire, &mut pc).ok()?,
                I::GetE { arr, idx, .. } if arr == input && idx != input)
            {
                return None;
            }
            used = true;
        }
    }
    if !used {
        return None;
    }
    // The handoff still requires ordinary execution at its exact PC.
    // Check the union of both sets of observations on every issuance.
    let caller_calls = call_guard(module, caller, body, &calls::<48>(body, true)?, Some(handoff))?;
    let reader_calls = super::private_calls(module, callee, &reader)?;
    Some(ListPlan {
        binding,
        length,
        calls: caller_calls.with_callee(reader_calls)?,
        borrowed: Some(Reader {
            argument,
            after_cleanup: body
                .terminal_cleanup(root)
                .map(u16::try_from)
                .transpose()
                .ok()?,
            caller,
        }),
    })
}
