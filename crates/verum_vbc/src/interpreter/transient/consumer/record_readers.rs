//! Confinement of a borrowed record and its numeric array fields. Prove
//! operand use on the wire, independently of the declared return type.
//! The owner checks the actual backings and their elements and revokes
//! the grant on unwind or on a non-scalar unbound method at any depth.

use super::{
    Body, FunctionId, I, List, Maybe, Prefix, Reg, TypeRef, VbcModule, decode_instruction,
};
use crate::{
    interpreter::{
        InterpreterState,
        dispatch_table::handlers::{direct_calls, permits_native_body},
        env_flags::{self, Flag},
        transient::verified_entry,
    },
    types::{CbgrTier, Mutability, TypeId, TypeKind},
};

const MAX_READERS: usize = 32;
const MAX_SITES: usize = 96;
const MAX_WORK: usize = 128 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Loan {
    callee: FunctionId,
    parameter: Reg,
    owner: TypeId,
    mutable: bool,
}

/// A compiled reader may never enter the interpreter at a nested Call.
/// Prove the operand window from its immutable wire and the shared route
/// selector, independently of JIT compilation or branch coverage. Leave
/// unresolved sites subject to the existing runtime selection requirement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReaderCall {
    Positional(FunctionId),
    Observed(FunctionId, u16),
}

pub(super) fn positional_target(module: &VbcModule, raw: u32, count: u8) -> Maybe<FunctionId> {
    let target = module.resolved_function_id(raw);
    if target.0 != raw
        || crate::stub_ranges::is_stub_id(raw)
        || crate::stub_ranges::is_xmod_name_reference(raw)
        || crate::stub_ranges::is_remap_poison(raw)
    {
        return None;
    }
    let f = module.get_function(target)?;
    (f.id == target
        && f.params.len() == usize::from(count)
        && !f.requires_intrinsic_implementation()
        && permits_native_body(module, f))
    .then_some(target)
}

#[derive(Debug, Default)]
pub(in crate::interpreter) struct RecordReaders {
    readers: List<Loan>,
    sites: List<ReaderCall>,
    work: usize,
}

impl RecordReaders {
    pub(in crate::interpreter) fn permitted(&self, state: &InterpreterState) -> bool {
        !self.readers.is_empty()
            && state.pending_call_witness.is_none()
            && !env_flags::is_set(Flag::TraceCalls)
            && !env_flags::is_set(Flag::TraceProcess)
            && self
                .readers
                .iter()
                .all(|loan| verified_entry(state, loan.callee))
            && self.sites.iter().all(|&site| match site {
                ReaderCall::Positional(target) => verified_entry(state, target),
                ReaderCall::Observed(id, pc) => {
                    direct_calls::Sites::reads_only_arguments(state, id, pc)
                }
            })
    }

    // The caller proves the edge into this frame and excludes other aliases
    // in its argument window. A forwarded loan below is the sole argument.
    pub(in crate::interpreter) fn add(
        &mut self,
        module: &VbcModule,
        callee: FunctionId,
        parameter: Reg,
        owner: TypeId,
        mutable: bool,
    ) -> Maybe<()> {
        let first = self.readers.len();
        let sites = self.sites.len();
        self.enqueue(Loan {
            callee,
            parameter,
            owner,
            mutable,
        })?;
        // Each distinct obligation is checked once. Even mutual recursion
        // cannot obtain a grant before the whole reachable set is closed.
        let mut next = first;
        while let Some(&loan) = self.readers.get(next) {
            if self.check(module, loan).is_none() {
                self.readers.truncate(first);
                self.sites.truncate(sites);
                return None;
            }
            next += 1;
        }
        Some(())
    }

    fn enqueue(&mut self, loan: Loan) -> Maybe<()> {
        if !self.readers.contains(&loan) {
            if self.readers.len() == MAX_READERS {
                return None;
            }
            self.readers.push(loan);
        }
        Some(())
    }

    fn charge(&mut self, steps: usize) -> Maybe<()> {
        self.work = self.work.checked_add(steps)?;
        (self.work <= MAX_WORK).then_some(())
    }

    fn check(&mut self, module: &VbcModule, loan: Loan) -> Maybe<()> {
        let Loan {
            callee,
            parameter,
            owner,
            mutable,
        } = loan;
        let ty = module.get_type(owner)?;
        let f = module.get_function(callee)?;
        if ty.kind != TypeKind::Record
            || ty.drop_fn.is_some()
            || !ty.type_params.is_empty()
            || f.id != callee
            || f.arity() > usize::from(f.register_count)
            || f.is_generator
            || f.closure_capture_count.is_some()
            || !f.type_params.is_empty()
            || f.invocation_type_params != 0
        {
            return None;
        }
        let index = usize::from(parameter.0);
        let abi = &f.params.get(index)?.type_ref;
        let declared = match &f.semantic_params {
            Some(_) => f.semantic_parameter_types()?[index].as_ref().unwrap_or(abi),
            None => abi,
        };
        let TypeRef::Reference {
            inner,
            mutability,
            tier: CbgrTier::Tier0,
        } = declared
        else {
            return None;
        };
        let writes = *mutability == Mutability::Mutable;
        if !matches!(inner.as_ref(), TypeRef::Concrete(id) if *id == owner)
            || (writes && !mutable)
            || (!matches!(abi, TypeRef::Concrete(id) if *id == owner)
                && !matches!(abi, TypeRef::Reference { inner, mutability: m, tier: CbgrTier::Tier0 }
                    if m == mutability && matches!(inner.as_ref(), TypeRef::Concrete(id) if *id == owner)))
        {
            return None;
        }
        let body = Body::read_with(module, f, super::Vocabulary::Record, None)?;
        self.charge(body.steps.len())?;
        let mut labels = vec![false; body.steps.len()];
        for step in &body.steps {
            if step.borrow.is_some()
                || step.writes == Some(parameter)
                || matches!(step.prefix, Prefix::Observer)
            {
                return None;
            }
            if let Some(target) = step.target {
                labels[target] = true;
            }
            if let Some(args) = step.args {
                if step.receiver.is_none() {
                    if self.sites.len() == MAX_SITES {
                        return None;
                    }
                    self.sites.push(match step.exact_call {
                        Some(target) => ReaderCall::Positional(target),
                        None => ReaderCall::Observed(callee, (step.pc + 1).try_into().ok()?),
                    });
                } else if step.exact_call.is_none() && !(step.plain_method && args.count == 0) {
                    return None;
                }
            }
        }
        for (i, step) in body.steps.iter().enumerate() {
            if !step.operand(parameter) {
                continue;
            }
            let mut pc = step.pc;
            let (slot, forwarding) = match decode_instruction(body.wire, &mut pc).ok()? {
                I::GetF {
                    obj,
                    field_idx,
                    dst,
                } if obj == parameter => {
                    let field = ty.fields.get(field_idx as usize)?;
                    let TypeRef::Array { element, .. } = field.declaration_type.as_ref()? else {
                        return None;
                    };
                    if !matches!(element.as_ref(), TypeRef::Concrete(id) if id.is_numeric()) {
                        return None;
                    }
                    (dst, false)
                }
                I::Mov { src, dst } if src == parameter => (dst, true),
                _ => return None,
            };
            // A bound receiver may leave an address across later writes.
            // Unbound zero-argument calls have a separate dynamic guard.
            self.charge(body.steps.len())?;
            if body
                .steps
                .iter()
                .any(|s| s.receiver == Some(slot) && !s.plain_method)
            {
                return None;
            }
            body.walk(i + 1, None, |s| {
                if s.operand(slot) {
                    let mut pc = s.pc;
                    match decode_instruction(body.wire, &mut pc).ok()? {
                        I::GetE { arr, idx, .. } if !forwarding && arr == slot && idx != slot => {}
                        I::SetE { arr, idx, value }
                            if !forwarding
                                && writes
                                && arr == slot
                                && idx != slot
                                && value != slot =>
                        {
                            numeric_store(&body, &labels, body.index(s.pc)?, value)?;
                        }
                        I::Call { func_id, args, .. }
                            if forwarding && args.count == 1 && args.start == slot =>
                        {
                            let target = module
                                .resolve_band_id(func_id)
                                .unwrap_or(FunctionId(func_id));
                            if module.get_function(target)?.arity() != 1 {
                                return None;
                            }
                            self.enqueue(Loan {
                                callee: target,
                                parameter: Reg(0),
                                owner,
                                mutable: writes,
                            })?;
                        }
                        _ => return None,
                    }
                }
                Some(s.writes != Some(slot))
            })?;
        }
        Some(())
    }
}

/// The caller proved a single entry to the loan shuffle and a Call that
/// overwrites this slot on success. On failure the old reference may still
/// be there. Check all handlers, including handlers reached by rethrow.
pub(super) fn overwritten_on_success(body: &Body<'_>, temp: Reg, loan_index: usize) -> Maybe<()> {
    let loan = body.steps.get(loan_index)?;
    loan.borrow?;
    let mut absent = None;
    let mut other = None;
    let mut scopes = 0;
    for (i, step) in body.steps.iter().enumerate() {
        if !step.handler {
            continue;
        }
        let target = step.target?;
        if !body.steps.get(target)?.operand(temp) {
            other = Some(target);
            continue;
        }

        // An earlier lifetime may have a cleanup at this target. Exclude
        // one target only, and check *every* registration of that target.
        // Until TryEnd this must be the top handler in the frame. Throw
        // pops it, so a path on which it stays active uses normal edges.
        // Reject nested registrations instead of guessing which end pops it.
        scopes += 1;
        if scopes > 8 || absent.is_some_and(|old| old != target) {
            return None;
        }
        body.walk_edges(i + 1, false, None, |s| {
            if s.handler || s.pc == loan.pc {
                return None;
            }
            let mut pc = s.pc;
            Some(!matches!(
                decode_instruction(body.wire, &mut pc).ok()?,
                I::TryEnd
            ))
        })?;
        absent = Some(target);
    }
    if let Some(start) = other {
        // Suppress only the initial seed. Ordinary branches and registrations
        // from a different handler must still reach the excluded target.
        body.walk(start, absent, |s| {
            (!s.operand(temp)).then_some(s.writes != Some(temp))
        })?;
    }
    Some(())
}

// Numeric writes require a dominating numeric producer in this block.
// A branch or handler must not enter between it and the store. Cross
// only operations with a known, single destination and no hidden writes.
fn numeric_store(body: &Body<'_>, labels: &[bool], store: usize, value: Reg) -> Maybe<()> {
    for i in (0..store).rev().take(16) {
        if labels[i + 1] {
            return None;
        }
        let step = &body.steps[i];
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::BinaryF { dst, .. } | I::LoadI { dst, .. } | I::LoadF { dst, .. }
                if dst == value =>
            {
                return Some(());
            }
            I::BinaryI { dst, .. } | I::LoadI { dst, .. } | I::GetF { dst, .. } if dst != value => {
            }
            _ => return None,
        }
    }
    None
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/record_readers.rs"]
mod tests;
