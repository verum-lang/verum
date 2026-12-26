//! Per-VM protocol declarations and fully resolved monomorphic calls.
use crate::module::BoundMethodResult;
use crate::types::{ProtocolId, StringId, TypeId, TypeRef};
use crate::{FunctionId, VbcModule};
use std::sync::{Arc, Weak};
use verum_common::{List, Maybe};

const SLOTS: usize = 256;

#[inline]
fn slot(receiver: TypeId, selector: StringId, tag: u8) -> usize {
    let hash = receiver.0.wrapping_mul(0x9e37_79b1)
        ^ selector.0.wrapping_mul(0x85eb_ca77)
        ^ u32::from(tag);
    (hash ^ (hash >> 16)) as usize & (SLOTS - 1)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Key {
    receiver: TypeId,
    selector: StringId,
    arity: u8,
}

impl Key {
    /// Only the concrete, witness-free form is completely described by
    /// these three IDs. Applied protocols and generic methods use the resolver.
    #[inline]
    pub(super) fn new(
        receiver: &TypeRef,
        selector: StringId,
        arity: u8,
        protocol: Maybe<&TypeRef>,
        witnesses: &[TypeRef],
    ) -> Maybe<Self> {
        match (receiver, protocol, witnesses) {
            (TypeRef::Concrete(id), None, []) => Some(Self {
                receiver: *id,
                selector,
                arity,
            }),
            _ => None,
        }
    }

    #[inline]
    fn slot(self) -> usize {
        slot(self.receiver, self.selector, self.arity)
    }
}

#[derive(Clone, Copy, Debug)]
struct Member {
    head: TypeId,
    selector: StringId,
    protocol: ProtocolId,
    static_only: bool,
    parameterized: bool,
}

#[derive(Debug, Default)]
pub(super) struct BoundCache {
    // Keep the allocation identity alive without retaining its contents.
    // A replacement (including Arc::make_mut) cannot reuse this address.
    owner: Weak<VbcModule>,
    slots: List<Maybe<(Key, FunctionId)>>,
    members: List<Maybe<Member>>,
    #[cfg(test)]
    owner_hits: usize,
    #[cfg(test)]
    owner_scans: usize,
}

impl BoundCache {
    #[inline]
    pub(super) fn lookup(&self, module: &Arc<VbcModule>, key: Key) -> Maybe<FunctionId> {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        let (stored, target) = (*self.slots.get(key.slot())?)?;
        (stored == key).then_some(target)
    }

    fn prepare(&mut self, module: &Arc<VbcModule>) {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            self.slots.clear();
            self.members.clear();
            self.owner = Arc::downgrade(module);
        }
    }

    /// Record positive results only, after checking all candidate rows and
    /// confirming the chosen body requires no synthesized type arguments.
    pub(super) fn record(&mut self, module: &Arc<VbcModule>, key: Key, target: FunctionId) {
        self.prepare(module);
        if self.slots.is_empty() {
            self.slots.resize(SLOTS, None);
        }
        self.slots[key.slot()] = Some((key, target));
    }

    /// The selector names both the qualifier and member in this module. Cache
    /// only their unique declaration for this exact nominal step. The actual
    /// implementation and all type arguments are resolved on every call.
    pub(super) fn resolve(
        &mut self,
        module: &Arc<VbcModule>,
        receiver: &TypeRef,
        selector: StringId,
        arity: u8,
        applied: Maybe<&TypeRef>,
        witnesses: &[TypeRef],
    ) -> BoundMethodResult {
        module.bound_protocol_method(
            receiver,
            selector,
            arity,
            applied,
            witnesses,
            &mut |head, qualifier, name, static_only| {
                let index = slot(head, selector, u8::from(static_only));
                if self.owner.as_ptr() == Arc::as_ptr(module)
                    && let Some(Some(member)) = self.members.get(index)
                    && member.head == head
                    && member.selector == selector
                    && member.static_only == static_only
                {
                    #[cfg(test)]
                    {
                        self.owner_hits += 1;
                    }
                    return Ok(Some((member.protocol, member.parameterized)));
                }
                #[cfg(test)]
                {
                    self.owner_scans += 1;
                }
                let selected = module.protocol_member_owner(head, qualifier, name, static_only)?;
                if let Some((protocol, parameterized)) = selected {
                    self.prepare(module);
                    if self.members.is_empty() {
                        self.members.resize(SLOTS, None);
                    }
                    self.members[index] = Some(Member {
                        head,
                        selector,
                        protocol,
                        static_only,
                        parameterized,
                    });
                }
                Ok(selected)
            },
        )
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/bound_cache.rs"]
mod tests;
