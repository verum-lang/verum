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
        dispatch_table::handlers::direct_calls,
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

pub(super) use crate::interpreter::dispatch_table::handlers::positional_target;

/// The VM verifies a dense prefix of one image. The greatest required ID
/// covers every statically selected function, including callees which never
/// receive a loan. Only unresolved sites need an individual runtime check.
#[derive(Debug, Default)]
pub(super) struct ReaderGuard {
    highest: Maybe<FunctionId>,
    observed: List<(FunctionId, u16)>,
}

impl ReaderGuard {
    // Caller and producer have independent discovery bounds, but use one
    // verified prefix of the same image. Preserve the caller of every site,
    // including calls at the same operand PC in different functions.
    pub(super) fn with_producer(mut self, producer: Self) -> Maybe<Self> {
        self.highest = Some(FunctionId(self.highest?.0.max(producer.highest?.0)));
        self.observed.extend(producer.observed);
        Some(self)
    }

    pub(super) fn permitted(&self, state: &InterpreterState) -> bool {
        self.permitted_with(state, verified_entry)
    }

    pub(super) fn permitted_with(
        &self,
        state: &InterpreterState,
        checked: impl Fn(&InterpreterState, FunctionId) -> bool,
    ) -> bool {
        self.highest.is_some_and(|id| checked(state, id))
            && state.pending_call_witness.is_none()
            && !env_flags::is_set(Flag::TraceCalls)
            && !env_flags::is_set(Flag::TraceProcess)
            && self
                .observed
                .iter()
                .all(|&(caller, pc)| direct_calls::Sites::reads_only_arguments(state, caller, pc))
    }
}

/// Join in declaration order. A possible SetE dominates a route whose
/// implicit operands are known only at dispatch. Absent is the identity for
/// an empty graph and has meaning only once all the loan proofs succeed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum FieldStores {
    #[default]
    Absent,
    Unresolved,
    Possible,
}

/// Temporary proof search. Only its guard and store summary survive.
#[derive(Debug, Default)]
pub(super) struct RecordReaders {
    guard: ReaderGuard,
    stores: FieldStores,
    readers: List<Loan>,
    reader_sites: usize,
    caller_sites: usize,
    work: usize,
}

impl RecordReaders {
    pub(super) fn field_stores(&self) -> FieldStores {
        if self.guard.observed.is_empty() {
            self.stores
        } else {
            self.stores.max(FieldStores::Unresolved)
        }
    }

    pub(super) fn finish(self) -> Maybe<ReaderGuard> {
        self.guard.highest?;
        Some(self.guard)
    }

    pub(super) fn require_verified(&mut self, id: FunctionId) {
        if self.guard.highest.is_none_or(|old| id.0 > old.0) {
            self.guard.highest = Some(id);
        }
    }

    pub(super) fn require_observed(&mut self, caller: FunctionId, pc: u16) -> Maybe<()> {
        if self.caller_sites == 48 || pc == 0 {
            return None;
        }
        self.caller_sites += 1;
        self.guard.observed.push((caller, pc));
        Some(())
    }

    // The caller proves the edge into this frame and excludes other aliases
    // in its argument window. A forwarded loan below is the sole argument.
    pub(super) fn add(
        &mut self,
        module: &VbcModule,
        callee: FunctionId,
        parameter: Reg,
        owner: TypeId,
        mutable: bool,
    ) -> Maybe<()> {
        let first = self.readers.len();
        let observed = self.guard.observed.len();
        let highest = self.guard.highest;
        let stores = self.stores;
        let reader_sites = self.reader_sites;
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
                self.guard.observed.truncate(observed);
                self.guard.highest = highest;
                self.stores = stores;
                self.reader_sites = reader_sites;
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
            self.require_verified(loan.callee);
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
        let mut facts = vec![StoreFacts::default(); body.steps.len()];
        for (index, step) in body.steps.iter().enumerate() {
            if step.borrow.is_some()
                || step.writes == Some(parameter)
                || matches!(step.prefix, Prefix::Observer)
            {
                return None;
            }
            if let Some(target) = step.target {
                facts[target].entry = true;
            }
            if let Some(args) = step.args {
                if step.receiver.is_none() {
                    if self.reader_sites == MAX_SITES {
                        return None;
                    }
                    self.reader_sites += 1;
                    if step.exact_call.is_none() {
                        self.guard
                            .observed
                            .push((callee, (step.pc + 1).try_into().ok()?));
                    }
                    // Observing the route does not establish that the resolved
                    // target is inside the verified part of this image.
                    self.require_verified(
                        super::record_calls::direct_call(module, &body, index)?.0,
                    );
                } else {
                    self.stores = self.stores.max(FieldStores::Unresolved);
                    if let Some(target) = step.exact_call {
                        self.require_verified(target);
                    } else if !(step.plain_method && args.count == 0) {
                        return None;
                    }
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
                            facts[body.index(s.pc)?].projected_store = Some(value);
                        }
                        I::Call { func_id, args, .. }
                            if forwarding && args.count == 1 && args.start == slot =>
                        {
                            let target = module.resolved_function_id(func_id);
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
        // Projections can be taken in a different order from the stores.
        // Check their values once in wire order so that a backwards walk
        // can only cross stores already checked in this frame.
        for (store, fact) in facts.iter().enumerate() {
            if let Some(value) = fact.projected_store {
                numeric_store(&body, &facts, store, value)?;
                // Even a numeric producer can change the erased word.
                self.stores = FieldStores::Possible;
            }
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

#[derive(Clone, Copy, Default)]
struct StoreFacts {
    entry: bool,
    projected_store: Maybe<Reg>,
}

// Trace the stored word back through copies in one basic block. An earlier
// checked field store writes a collection element, never a register. Do not
// cross an arbitrary store, a call, or an incoming branch/handler edge.
fn numeric_store(body: &Body<'_>, facts: &[StoreFacts], store: usize, mut value: Reg) -> Maybe<()> {
    for i in (0..store).rev().take(16) {
        if facts[i + 1].entry {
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
            I::Mov { dst, src } if dst == value => value = src,
            I::BinaryI { dst, .. }
            | I::BinaryF { dst, .. }
            | I::LoadI { dst, .. }
            | I::LoadF { dst, .. }
            | I::LoadK { dst, .. }
            | I::Mov { dst, .. }
            | I::GetF { dst, .. }
                if dst != value => {}
            I::SetE { .. } if facts[i].projected_store.is_some() => {}
            _ => return None,
        }
    }
    None
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/record_readers.rs"]
mod tests;
