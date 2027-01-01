//! Specialize read-only OSR inputs derived from a confined direct return.
//! The declared extent is only a candidate. Entry still checks the actual
//! descriptor, length, capabilities and complete backing before native code.

use super::{
    FunctionId, Instruction as I, MAX_JIT_REGISTERS, MAX_JIT_VIEWS, RegisterSet, VbcModule,
    VerifiedOsrLoop, ViewKind, classify_fixed_array_inner,
};
use crate::interpreter::{dispatch_table::handlers::positional_target, returned_array_binding};

pub(super) fn specialize(
    module: &VbcModule,
    caller: FunctionId,
    decoded: &[(u32, u32, I)],
    singles: &mut [VerifiedOsrLoop],
    chains: &mut [VerifiedOsrLoop],
) {
    let mut candidates = RegisterSet::default();
    let mut blocked = RegisterSet::default();
    for osr in singles.iter().chain(chains.iter()) {
        let body = &osr.region;
        if body.func_id != caller {
            return;
        }
        for view in &body.view_params {
            let r = usize::from(view.param_idx);
            if r >= usize::from(MAX_JIT_REGISTERS) {
                return;
            }
            if !body.has_calls
                && !body.has_runtime_ops
                && !view.writable
                && matches!(view.kind, ViewKind::DynamicArray { .. })
            {
                candidates.insert(r);
            } else {
                blocked.insert(r);
            }
        }
    }
    if candidates == RegisterSet::default() {
        return;
    }

    // Never re-run a whole-body proof per loop or per GetE. Bound the
    // number of distinct producer attempts even for hostile wire inputs.
    let mut remaining = MAX_JIT_VIEWS;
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
            || blocked.contains(r)
        {
            continue;
        }
        let Some(producer) = positional_target(module, *func_id, args.count) else {
            continue;
        };
        let Some((elem, length)) = module
            .get_function(producer)
            .and_then(|f| classify_fixed_array_inner(&f.return_type))
        else {
            continue;
        };
        if remaining == 0 {
            break;
        }
        remaining -= 1;
        blocked.insert(r);
        if returned_array_binding(module, producer, caller, *resume, *dst) != Some(*binding) {
            continue;
        }
        // The head validates each shared prefix. A chain must never
        // assume a fixed extent behind a dynamic prefix check.
        for osr in singles.iter_mut().chain(chains.iter_mut()) {
            for view in &mut osr.region.view_params {
                if view.param_idx == binding.0 && view.kind == (ViewKind::DynamicArray { elem }) {
                    view.kind = ViewKind::FixedArray { elem, length };
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/interpreter/jit_returned_extent.rs"]
mod tests;
