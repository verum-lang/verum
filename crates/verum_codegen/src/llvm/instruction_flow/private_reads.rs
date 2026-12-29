//! Interleaved reads whose index comes from a typed variant. Track distinct
//! fresh allocations and complete receiver initializations across the CFG.
//! Receipts remain mandatory: no fact here bypasses the live-length guard.
use super::{
    InstructionFlow, ProvenVariantTag,
    selected_reads::{ReadSites, place_roles},
};
use crate::llvm::{
    Result,
    array_storage::{
        SELECTION_LIMIT,
        operands::{Assignment, Operands},
        private_reads::{Index, Repeat, Shape},
    },
};
use verum_common::{Map, Maybe, Set};
use verum_vbc::instruction::{Instruction as I, Reg};

const LIMIT: usize = 64;
// Alias facts and closed call-site history are separately bounded.
const STATE_LIMIT: usize = 2 * LIMIT;

fn roles(op: &I) -> Maybe<Operands> {
    use verum_vbc::encoding::decode_reg;
    let mut roles = place_roles(op)?;
    match op {
        I::TextExtended { operands, .. } => {
            // place_roles checked the exact sub-opcode, operands and end.
            let mut offset = 0;
            roles.assignment = Assignment::Overwrite(decode_reg(operands, &mut offset).ok()?);
            roles.escapes.push(decode_reg(operands, &mut offset).ok()?);
        }
        I::Concat { dst, a, b } => {
            roles.assignment = Assignment::Overwrite(*dst);
            roles.escapes.extend([*a, *b]);
        }
        I::DebugPrint { value } | I::Ret { value } => roles.escapes.push(*value),
        I::JmpIf { cond, .. } | I::JmpNot { cond, .. } => roles.escapes.push(*cond),
        I::Len { arr, .. } | I::SetE { arr, .. } => roles.escapes.push(*arr),
        _ => {}
    }
    Some(roles)
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Integer,
    Flag,
    Building(Shape),
    Forwarded(Shape, usize),
    Receiver(Shape, usize),
    Variant(Index),
    Payload(Index),
}

#[derive(Clone, Default)]
struct State {
    // A partial alias on even one predecessor loses the entire allocation.
    owners: Map<usize, Set<Reg>>,
    values: Map<Reg, Value>,
    exposed: Set<(Reg, usize)>,
    // The forwarder's old temporary must be overwritten before any use.
    retired: Set<Reg>,
}

impl State {
    fn size(&self) -> usize {
        self.exposed.len()
            + self.retired.len()
            + self.values.len()
            + self.owners.values().map(|s| s.len()).sum::<usize>()
    }
    fn private(&self, r: Reg, except: Maybe<usize>) -> bool {
        !self
            .exposed
            .iter()
            .any(|&(slot, pc)| slot == r && Some(pc) != except)
    }
    fn step(&mut self, pc: usize, op: &I, plan: &Plan) -> Maybe<Read> {
        let roles = roles(op)?;
        // Do not erase history for an arbitrary write. Only the receiver's
        // actual entry alloca can disprove an apparent CallM slot escape,
        // and every use of that same cell is checked after adaptation.
        if let I::New { dst, .. } | I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } = *op {
            self.exposed
                .retain(|&(r, site)| r != dst || !plan.checked_slots.contains(&(site, r)));
        }
        // The tag CFG kills explicit assignments. An address-taking argument
        // can also rewrite a live IsVar condition without naming it as dst.
        // No unprojected guard survives such a handoff or a cleanup. An
        // already extracted, unexposed scalar word is independent of it.
        if roles.takes_places || matches!(op, I::DropTyped { .. }) {
            self.values.retain(|_, v| !matches!(v, Value::Variant(_)));
        }
        let mut read = None;
        let mut exposed = roles.escapes.clone();
        let mut value = None;
        let dst = match roles.assignment {
            Assignment::Overwrite(dst) | Assignment::Move(dst, _) => Some(dst),
            Assignment::None => None,
            _ => return None,
        };
        match *op {
            I::LoadI { .. } | I::LoadSmallI { .. } => value = Some(Value::Integer),
            I::LoadFalse { .. } | I::LoadTrue { .. } => value = Some(Value::Flag),
            I::New {
                type_id,
                field_count: fields @ 1..=32,
                ..
            } => {
                value = Some(Value::Building(Shape {
                    owner: type_id,
                    fields,
                    integers: 0,
                    flags: 0,
                }));
            }
            I::SetF {
                obj,
                field_idx,
                value: src,
            } => {
                let field = self.values.get(&src).copied();
                if let Some(Value::Building(shape)) = self.values.get_mut(&obj)
                    && field_idx < shape.fields
                    && obj != src
                    && matches!(field, Some(Value::Integer | Value::Flag))
                {
                    let mask = 1u32 << field_idx;
                    if (shape.integers | shape.flags) & mask != 0 {
                        return None;
                    }
                    if field == Some(Value::Integer) {
                        shape.integers |= mask;
                    } else {
                        shape.flags |= mask;
                    }
                    exposed.retain(|slot| *slot != obj);
                }
            }
            I::Call { dst, args, .. } if plan.identities.contains(&pc) => {
                if let Some(Value::Building(shape)) = self.values.get(&dst)
                    && args.start == dst
                    && args.count == 1
                    && self.private(dst, None)
                {
                    value = Some(Value::Forwarded(*shape, pc));
                }
            }
            I::CallM {
                receiver,
                args,
                dst,
                ..
            } => {
                if let Some(Value::Receiver(shape, identity)) = self.values.get(&receiver)
                    && args.count == 0
                    && dst != receiver
                    && self.private(receiver, Some(pc))
                    && self.private(dst, None)
                {
                    value = Some(Value::Variant(Index {
                        shape: *shape,
                        identity: *identity,
                        method: pc,
                    }));
                    exposed.retain(|slot| *slot != receiver);
                }
            }
            I::Mov { dst, src } if dst == src => return Some(None),
            I::Mov { dst, src } => {
                if self.retired.contains(&src) {
                    return None;
                }
                match self.values.get(&src).copied() {
                    Some(Value::Forwarded(shape, identity)) => {
                        self.values.remove(&src);
                        self.retired.insert(src);
                        value = Some(Value::Receiver(shape, identity));
                    }
                    Some(v @ (Value::Integer | Value::Flag | Value::Payload(_))) => value = Some(v),
                    _ => {
                        self.values.remove(&src);
                    }
                }
                self.owners.retain(|_, aliases| {
                    if aliases.contains(&dst) {
                        return false;
                    }
                    if aliases.contains(&src) {
                        if self.exposed.iter().any(|&(r, _)| r == dst) {
                            return false;
                        }
                        aliases.insert(dst);
                    }
                    true
                });
            }
            I::GetVariantData {
                variant, field: 0, ..
            } => {
                if let Some(Value::Variant(index)) = self.values.get(&variant)
                    && matches!(
                        plan.tags.get(&pc),
                        Some(ProvenVariantTag::Is(1) | ProvenVariantTag::IsNot(0))
                    )
                {
                    value = Some(Value::Payload(*index));
                }
            }
            I::IsVar {
                value: src, dst, ..
            } if self.private(dst, None) => {
                if matches!(self.values.get(&src), Some(Value::Variant(_))) {
                    exposed.clear();
                }
            }
            I::GetE { arr, idx, dst } => {
                if self.retired.contains(&arr) {
                    return None;
                }
                self.values.remove(&arr);
                let index = match self.values.get(&idx) {
                    Some(Value::Payload(index)) => Some(Some(*index)),
                    Some(Value::Integer) if plan.repeated => Some(None),
                    _ => None,
                };
                if let Some(index) = index
                    && dst != idx
                    && self.private(idx, None)
                    && let Some((&site, _)) = self.owners.iter().find(|(site, aliases)| {
                        **site < pc
                            && aliases.contains(&arr)
                            && !aliases.contains(&dst)
                            && !aliases.contains(&idx)
                    })
                {
                    read = Some((arr, site, index));
                }
            }
            I::LoadK { .. }
            | I::CmpF { .. }
            | I::BinaryF { .. }
            | I::TextExtended { .. }
            | I::Concat { .. }
            | I::DebugPrint { .. }
            | I::Ref { .. }
            | I::RefLocal { .. }
            | I::Not { .. }
                if plan.repeated => {}
            I::JmpIf { .. }
            | I::JmpNot { .. }
            | I::Call { .. }
            | I::BindMethodReceiver { .. }
            | I::BindProtocolReceiver { .. }
            | I::SetCallWitness { .. }
            | I::LoadUnit { .. }
            | I::BinaryI { .. }
            | I::CmpI { .. }
            | I::CmpU { .. }
            | I::Nop
            | I::Jmp { .. }
            | I::TryBegin { .. }
            | I::TryEnd
            | I::DropTyped { .. } => {}
            // Operand roles below invalidate any referenced owner and kill
            // the destination. The conversion proves no new index fact.
            _ if Operands::scalar_conversion(op).is_some() => {}
            // A decoded unrelated instruction may still be a barrier. Preserve
            // the address history only, so later fresh allocations can start.
            _ => {
                if !self.retired.is_empty() {
                    return None;
                }
                self.owners.clear();
                self.values.clear();
            }
        }
        if roles
            .escapes
            .iter()
            .chain(exposed.iter())
            .any(|r| self.retired.contains(r))
        {
            return None;
        }
        if !matches!(op, I::Mov { .. }) {
            self.owners.retain(|_, aliases| {
                roles.preserves_slice_parameters(aliases)
                    && !exposed.iter().any(|r| aliases.contains(r))
            });
        }
        for reg in exposed {
            if !matches!(
                self.values.get(&reg),
                Some(Value::Integer | Value::Flag | Value::Payload(_))
            ) || roles.takes_places
                || matches!(op, I::DropTyped { .. })
            {
                self.values.remove(&reg);
            }
        }
        if roles.takes_places && !plan.identities.contains(&pc) {
            self.exposed.extend(roles.escapes.iter().map(|&r| (r, pc)));
        }
        if let Some(dst) = dst {
            self.retired.remove(&dst);
            self.values.remove(&dst);
            if let Some(v) = value
                && (matches!(v, Value::Receiver(..)) || self.private(dst, None))
            {
                self.values.insert(dst, v);
            }
            if plan.producers.contains(&pc) {
                self.owners.remove(&pc);
                if self.private(dst, None) {
                    self.owners.insert(pc, Set::from_iter([dst]));
                }
            }
        }
        (self.size() <= STATE_LIMIT).then_some(read)
    }
}

fn merge(a: &mut Maybe<State>, b: &Maybe<State>) -> bool {
    let Some(left) = a else {
        return false;
    };
    let Some(right) = b else {
        *a = None;
        return true;
    };
    let before = left.size();
    left.values.retain(|r, v| right.values.get(r) == Some(v));
    left.owners
        .retain(|site, aliases| right.owners.get(site) == Some(aliases));
    let lost = before != left.size();
    left.exposed.extend(right.exposed.iter().copied());
    left.retired.extend(right.retired.iter().copied());
    if left.size() > STATE_LIMIT {
        *a = None;
        return true;
    }
    lost || before != left.size()
}

type Read = Maybe<(Reg, usize, Maybe<Index>)>;
struct Plan {
    repeated: bool,
    checked_slots: Set<(usize, Reg)>,
    producers: Set<usize>,
    identities: Set<usize>,
    tags: Map<usize, ProvenVariantTag>,
}
impl Plan {
    fn step(&self, state: &mut Maybe<State>, pc: usize, op: &I) -> Read {
        let Some(read) = state.as_mut()?.step(pc, op, self) else {
            *state = None;
            return None;
        };
        read
    }
}

impl InstructionFlow {
    pub(in crate::llvm) fn private_read_sites(
        &self,
        body: &[I],
        selected: impl Fn(u32, u8) -> (bool, bool),
    ) -> Result<ReadSites> {
        self.prove_reads(body, selected, false)
    }

    fn prove_reads(
        &self,
        body: &[I],
        selected: impl Fn(u32, u8) -> (bool, bool),
        repeated: bool,
    ) -> Result<ReadSites> {
        let mut reads = ReadSites::default();
        if body.is_empty()
            || body.len() > SELECTION_LIMIT
            || !body.iter().any(|op| matches!(op, I::GetE { .. }))
            || !repeated
                && !body
                    .iter()
                    .any(|op| matches!(op, I::GetVariantData { field: 0, .. }))
        {
            return Ok(reads);
        }
        let mut producers = Set::new();
        let mut identities = Set::new();
        for (pc, op) in body.iter().enumerate() {
            if let I::Call { func_id, args, dst } = op
                && self.reachable[pc]
                && place_roles(op).is_some()
            {
                match selected(*func_id, args.count) {
                    (true, false) => {
                        producers.insert(pc);
                    }
                    (false, true) if args.count == 1 && args.start == *dst => {
                        identities.insert(pc);
                    }
                    _ => {}
                }
            }
        }
        if producers.is_empty()
            || producers.len() > LIMIT
            || (!repeated && identities.is_empty())
            || identities.len() > LIMIT
        {
            return Ok(reads);
        }
        let mut checked_slots = Set::new();
        if repeated {
            let first = producers.iter().copied().min().unwrap_or(0);
            let scratch = Set::from_iter(body.iter().skip(first).filter_map(|op| match op {
                I::New { dst, .. } | I::GetE { idx: dst, .. } => Some(*dst),
                _ => None,
            }));
            for (pc, op) in body.iter().enumerate() {
                if let I::CallM { receiver, args, .. } = op
                    && self.reachable[pc]
                    && args.count == 0
                    && scratch.contains(receiver)
                {
                    checked_slots.insert((pc, *receiver));
                }
            }
            if checked_slots.len() > LIMIT {
                return Ok(reads);
            }
        }
        let plan = Plan {
            repeated,
            checked_slots,
            producers,
            identities,
            tags: self.proven_variant_tags(body)?,
        };
        let entries = self.propagate_inputs(
            body,
            Some(State::default()),
            &None,
            |block, state| {
                for pc in block {
                    plan.step(state, pc, &body[pc]);
                }
            },
            merge,
        )?;
        for (block, entry) in entries.into_iter().enumerate() {
            let Some(mut state) = entry else {
                continue;
            };
            for pc in self.reachable_block(block, body.len()) {
                if let Some((arr, site, index)) = plan.step(&mut state, pc, &body[pc]) {
                    reads.reads.insert(pc, (arr, site));
                    if let Some(index) = index {
                        reads.indices.insert(pc, index);
                    }
                }
            }
        }
        reads.identities = plan.identities;
        reads.checked_slots = plan.checked_slots;
        Ok(reads)
    }
}

impl InstructionFlow {
    /// Unlike a List already known at every return, an independently proved
    /// repetition is usable only if all its caller's accesses are accounted
    /// for. Keep the generic storage barrier for unrelated operations.
    pub(in crate::llvm) fn repeated_read_sites(
        &self,
        body: &[I],
        selected: impl Fn(u32, u8) -> (Maybe<Repeat>, bool),
    ) -> Result<ReadSites> {
        let mut plan = self.prove_reads(
            body,
            |id, n| {
                let (repeat, identity) = selected(id, n);
                (repeat.is_some(), identity)
            },
            true,
        )?;
        let candidates = Set::from_iter(plan.reads.values().map(|&(_, site)| site));
        for site in candidates {
            let I::Call { dst, func_id, args } = body[site] else {
                continue;
            };
            let Some(repeat) = selected(func_id, args.count).0 else {
                continue;
            };
            if self.closed_reads(body, site, repeat, &plan) {
                plan.repeated.insert(site, (dst, repeat));
            }
        }
        plan.reads
            .retain(|_, (_, site)| plan.repeated.contains_key(site));
        Ok(plan)
    }

    fn closed_reads(&self, body: &[I], site: usize, repeat: Repeat, plan: &ReadSites) -> bool {
        use verum_vbc::TypeRef;
        let I::Call {
            dst: temp, args, ..
        } = body[site]
        else {
            return false;
        };
        let Some(&I::Mov { dst: owner, src }) = body.get(site + 1) else {
            return false;
        };
        if owner == temp
            || src != temp
            || self.starts.binary_search(&(site + 1)).is_ok()
            || args.iter().any(|arg| arg == temp || arg == owner)
        {
            return false;
        }
        let private = Set::from_iter([owner, temp]);
        for (pc, op) in body.iter().enumerate() {
            if !self.reachable[pc] || pc == site || pc == site + 1 {
                continue;
            }
            match op {
                I::GetE { arr, idx, dst } if *arr == owner => {
                    if private.contains(idx)
                        || private.contains(dst)
                        || plan.reads.get(&pc) != Some(&(owner, site))
                    {
                        return false;
                    }
                }
                I::GetE { arr, .. } if *arr == temp => return false,
                I::DropTyped {
                    src,
                    type_ref: TypeRef::Array { element, length },
                } if *src == owner
                    && *length == repeat.length
                    && **element == TypeRef::Concrete(repeat.element) => {}
                I::LoadUnit { dst } if *dst == owner => {}
                // A value overwritten on the way into a call is not an
                // earlier publication of the result. Require a fresh local
                // definition in the same straight-line block, including for
                // edges that re-enter after an exceptional exit.
                I::Ref { dst, src } if *dst == temp && !private.contains(src) => {}
                I::Mov { dst, src }
                    if *src == temp
                        && !private.contains(dst)
                        && pc > 0
                        && self.starts.binary_search(&pc).is_err()
                        && matches!(body[pc-1],I::Ref{dst,..} if dst==temp) => {}
                I::RethrowException => {}
                _ if roles(op)
                    .is_some_and(|operands| operands.preserves_slice_parameters(&private)) => {}
                _ => return false,
            }
        }
        true
    }
}
