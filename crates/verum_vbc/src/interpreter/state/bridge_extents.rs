//! Physical bridge payloads indexed by base address. Keep only the last few
//! exact queries. Neighboring bytes can have different owners, even at a
//! one-past-end address. No capability or generation is cached here.
use std::cell::Cell;
use verum_common::{Maybe, OrderedMap};

const SLOTS: usize = 8;
const _: () = assert!(SLOTS.is_power_of_two() && SLOTS <= u8::BITS as usize);

#[derive(Debug, Clone, Copy, Default)]
struct Query {
    address: usize,
    base: usize,
    // Zero denotes a miss. An allocation of length zero contains no byte.
    size: usize,
}

/// One authority for the physical bounds of bridge allocations. Mutations
/// invalidate all queries, including misses and pointers into the interior.
#[derive(Debug, Clone, Default)]
pub struct BridgeExtents {
    entries: OrderedMap<usize, usize>,
    valid: Cell<u8>,
    recent: [Cell<Query>; SLOTS],
}

impl PartialEq for BridgeExtents {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
    }
}

impl Eq for BridgeExtents {}

impl BridgeExtents {
    /// Register or replace an allocation at the given address.
    pub fn insert(&mut self, base: usize, size: usize) -> Maybe<usize> {
        self.valid.set(0);
        self.entries.insert(base, size)
    }

    /// Unregister a physical allocation once its guards have drained.
    pub fn remove(&mut self, base: &usize) -> Maybe<usize> {
        self.valid.set(0);
        self.entries.remove(base)
    }

    /// Forget all addresses at the end of this address space.
    pub fn clear(&mut self) {
        self.valid.set(0);
        self.entries.clear();
    }

    /// Whether any physical allocations remain.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Number of indexed physical allocations.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Registered size at an exact base address.
    pub fn get(&self, base: &usize) -> Maybe<&usize> {
        self.entries.get(base)
    }

    /// Check for an exact allocation base, including zero-length blocks.
    pub fn contains_key(&self, base: &usize) -> bool {
        self.entries.contains_key(base)
    }

    /// Read-only view for ordered boundary checks and accounting.
    pub(crate) fn entries(&self) -> &OrderedMap<usize, usize> {
        &self.entries
    }

    /// Physical containment only. A retired payload can still be registered.
    #[inline]
    pub(crate) fn containing(&self, address: usize) -> Maybe<(usize, usize)> {
        if self.entries.is_empty() {
            return None;
        }
        let slot = ((address >> 3) ^ (address >> 8)) & (SLOTS - 1);
        let bit = 1u8 << slot;
        let valid = self.valid.get();
        if valid & bit != 0 {
            let hit = self.recent[slot].get();
            if hit.address == address {
                return (hit.size != 0).then_some((hit.base, hit.size));
            }
        }
        let result = self.lookup(address);
        let (base, size) = result.unwrap_or_default();
        self.recent[slot].set(Query {
            address,
            base,
            size,
        });
        self.valid.set(valid | bit);
        result
    }

    fn lookup(&self, address: usize) -> Maybe<(usize, usize)> {
        let (&base, &size) = self.entries.range(..=address).next_back()?;
        (address - base < size).then_some((base, size))
    }
}

#[cfg(test)]
#[path = "../../../tests/interpreter/bridge_extents.rs"]
mod tests;
