//! Per-VM memo for fully resolved monomorphic protocol calls.
use crate::types::{StringId, TypeId, TypeRef};
use crate::{FunctionId, VbcModule};
use std::sync::{Arc, Weak};
use verum_common::{List, Maybe};

const SLOTS: usize = 256;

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
        let hash = self.receiver.0.wrapping_mul(0x9e37_79b1)
            ^ self.selector.0.wrapping_mul(0x85eb_ca77)
            ^ u32::from(self.arity);
        (hash ^ (hash >> 16)) as usize & (SLOTS - 1)
    }
}

#[derive(Debug, Default)]
pub(super) struct BoundCache {
    // Keep the allocation identity alive without retaining its contents.
    // A replacement (including Arc::make_mut) cannot reuse this address.
    owner: Weak<VbcModule>,
    slots: List<Maybe<(Key, FunctionId)>>,
}

impl BoundCache {
    #[inline]
    pub(super) fn lookup(&self, module: &Arc<VbcModule>, key: Key) -> Maybe<FunctionId> {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        let (stored, target) = self.slots[key.slot()]?;
        (stored == key).then_some(target)
    }

    /// Record positive results only, after checking all candidate rows and
    /// confirming the chosen body requires no synthesized type arguments.
    pub(super) fn record(&mut self, module: &Arc<VbcModule>, key: Key, target: FunctionId) {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            self.slots.clear();
            self.slots.resize(SLOTS, None);
            self.owner = Arc::downgrade(module);
        }
        self.slots[key.slot()] = Some((key, target));
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/bound_cache.rs"]
mod tests;
