//! Specialize read-only OSR inputs derived from a confined direct return.
//! The declared extent is only a candidate. Entry still checks the actual
//! descriptor, length, capabilities and complete backing before native code.

use super::{
    ArrayElemKind, FunctionId, Instruction as I, MAX_JIT_REGISTERS, MAX_JIT_VIEWS, Reg,
    RegisterSet, VbcModule, VerifiedOsrLoop, ViewKind, classify_fixed_array_inner,
};
use crate::interpreter::{dispatch_table::handlers::positional_target, returned_array_bindings};

pub(super) fn specialize(
    module: &VbcModule,
    caller: FunctionId,
    decoded: &[(u32, u32, I)],
    singles: &mut [VerifiedOsrLoop],
    chains: &mut [VerifiedOsrLoop],
) {
    specialize_with(
        module,
        caller,
        decoded,
        singles,
        chains,
        returned_array_bindings(module, caller),
    );
}

fn specialize_with(
    module: &VbcModule,
    caller: FunctionId,
    decoded: &[(u32, u32, I)],
    singles: &mut [VerifiedOsrLoop],
    chains: &mut [VerifiedOsrLoop],
    mut prove: impl FnMut(FunctionId, u32, Reg) -> verum_common::Maybe<Reg>,
) {
    let mut candidates = RegisterSet::default();
    let mut floats = RegisterSet::default();
    let mut ints = RegisterSet::default();
    let mut blocked = RegisterSet::default();
    for osr in singles.iter().chain(chains.iter()) {
        let body = &osr.region;
        if body.func_id != caller {
            return;
        }
        for view in &body.view_params {
            if view.param_idx == super::LOCAL_OWNED_VIEW_PARAM {
                continue;
            }
            let r = usize::from(view.param_idx);
            if r >= usize::from(MAX_JIT_REGISTERS) {
                return;
            }
            if blocked.contains(r) {
                continue;
            }
            if !body.has_calls
                && !body.has_runtime_ops
                && !view.writable
                && let ViewKind::DynamicArray { elem } = view.kind
            {
                candidates.insert(r);
                match elem {
                    ArrayElemKind::Float => floats.insert(r),
                    ArrayElemKind::Int => ints.insert(r),
                    ArrayElemKind::TaggedValue => {}
                }
            } else {
                blocked.insert(r);
                candidates.remove(r);
            }
        }
    }
    if candidates == RegisterSet::default() {
        return;
    }

    // Never re-run a whole-body proof per loop or per GetE. Bound the
    // number of distinct producer attempts even for hostile wire inputs.
    let mut remaining = MAX_JIT_VIEWS;
    // Store only a compact index per register. Even when many alternatives
    // share an input, each view is visited once to gather and once to apply.
    const { assert!(MAX_JIT_VIEWS <= u8::MAX as usize) };
    let mut slots = [u8::MAX; MAX_JIT_REGISTERS as usize];
    let mut extents = [None; MAX_JIT_VIEWS];
    for pair in decoded.windows(2) {
        let [
            (_, resume, I::Call { dst, func_id, args }),
            (pc, _, I::Mov { src, dst: binding }),
        ] = pair
        else {
            continue;
        };
        let r = usize::from(binding.0);
        if src != dst
            || pc != resume
            || r >= usize::from(MAX_JIT_REGISTERS)
            || !candidates.contains(r)
        {
            continue;
        }
        // A positional target must retain its raw ID. Discard non-array
        // declarations before running the full call route selector.
        let Some((elem, length)) = module
            .get_function(FunctionId(*func_id))
            .and_then(|f| classify_fixed_array_inner(&f.return_type))
        else {
            continue;
        };
        let Some(producer) = positional_target(module, *func_id, args.count) else {
            continue;
        };
        // Charge even a type mismatch. A second site for the same register
        // must never get a fresh attempt, including after a failed proof.
        remaining -= 1;
        candidates.remove(r);
        let wanted = match elem {
            ArrayElemKind::Float => floats.contains(r),
            ArrayElemKind::Int => ints.contains(r),
            ArrayElemKind::TaggedValue => false,
        };
        if wanted && prove(producer, *resume, *dst) == Some(*binding) {
            slots[r] = remaining as u8;
            extents[remaining] = Some((elem, length));
        }
        if remaining == 0 || candidates == RegisterSet::default() {
            break;
        }
    }
    if extents.iter().all(Option::is_none) {
        return;
    }

    // The head validates each shared prefix. A chain must never
    // assume a fixed extent behind a dynamic prefix check.
    for osr in singles.iter_mut().chain(chains.iter_mut()) {
        for view in &mut osr.region.view_params {
            if view.param_idx == super::LOCAL_OWNED_VIEW_PARAM {
                continue;
            }
            let slot = slots[usize::from(view.param_idx)];
            if slot != u8::MAX
                && let Some((elem, length)) = extents[usize::from(slot)]
                && view.kind == (ViewKind::DynamicArray { elem })
            {
                view.kind = ViewKind::FixedArray { elem, length };
            }
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/interpreter/jit_returned_extent.rs"]
mod tests;
