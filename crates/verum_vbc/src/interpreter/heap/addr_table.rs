//! Compact open-addressed table for VM-internal pointer and ticket keys.
//!
//! Replaces cryptographic SipHash maps on hot VM internal directories
//! (`Objects::index`, `Objects::standalone`, `ProjectionTable`, receipt maps)
//! whose keys are VM-owned heap addresses or monotonic ticket IDs, never
//! untrusted guest hash keys. Uses a 3-instruction Fibonacci multiply-shift
//! mixer and backward-shift deletion (zero tombstones, zero degradation under
//! allocation/free churn), backed solely by `verum_common::List`.

use std::fmt;
use verum_common::List;

/// Integer key accepted by [`AddrTable`].
pub(super) trait AddrKey: Copy + Eq {
    fn as_u64(self) -> u64;
}

impl AddrKey for usize {
    #[inline(always)]
    fn as_u64(self) -> u64 {
        self as u64
    }
}

impl AddrKey for u64 {
    #[inline(always)]
    fn as_u64(self) -> u64 {
        self
    }
}

struct Slot<K, V> {
    key: K,
    value: Option<V>,
}

/// Fast open-addressed hash table keyed by `usize` or `u64`.
///
/// Allocates nothing while empty and short-circuits every lookup/removal on
/// `len == 0` in a single branch before hashing.
pub(super) struct AddrTable<K: AddrKey, V> {
    slots: List<Slot<K, V>>,
    len: usize,
    /// `64 - log2(slots.len())` when non-empty.
    shift: u32,
}

impl<K: AddrKey, V> Default for AddrTable<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K: AddrKey + fmt::Debug, V: fmt::Debug> fmt::Debug for AddrTable<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<K: AddrKey, V> AddrTable<K, V> {
    #[inline]
    pub(super) fn new() -> Self {
        Self {
            slots: List::new(),
            len: 0,
            shift: 64,
        }
    }

    #[cfg_attr(not(test), allow(dead_code))]
    #[inline(always)]
    pub(super) fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub(super) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    fn bucket(&self, key: K) -> usize {
        let k = key.as_u64();
        let h = (k ^ (k >> 16)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        (h >> self.shift) as usize
    }

    #[inline]
    pub(super) fn get(&self, key: &K) -> Option<&V> {
        if self.len == 0 {
            return None;
        }
        let k = *key;
        let mask = self.slots.len() - 1;
        let mut idx = self.bucket(k);
        loop {
            // SAFETY: `idx` is masked to `0..slots.len()` and `slots.len()` is a power of two.
            let slot = unsafe { self.slots.get_unchecked(idx) };
            match slot.value.as_ref() {
                Some(v) if slot.key == k => return Some(v),
                Some(_) => idx = (idx + 1) & mask,
                None => return None,
            }
        }
    }

    #[inline]
    pub(super) fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        if self.len == 0 {
            return None;
        }
        let k = *key;
        let mask = self.slots.len() - 1;
        let mut idx = self.bucket(k);
        loop {
            if self.slots[idx].value.is_none() {
                return None;
            }
            if self.slots[idx].key == k {
                return self.slots[idx].value.as_mut();
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    #[inline]
    pub(super) fn insert(&mut self, key: K, value: V) -> Option<V> {
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow(key);
        }
        let mask = self.slots.len() - 1;
        let mut idx = self.bucket(key);
        loop {
            if self.slots[idx].value.is_none() {
                self.slots[idx] = Slot {
                    key,
                    value: Some(value),
                };
                self.len += 1;
                return None;
            }
            if self.slots[idx].key == key {
                return self.slots[idx].value.replace(value);
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(super) fn get_or_insert_default(&mut self, key: K) -> &mut V
    where
        V: Default,
    {
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow(key);
        }
        let mask = self.slots.len() - 1;
        let mut idx = self.bucket(key);
        loop {
            if self.slots[idx].value.is_none() {
                self.slots[idx] = Slot {
                    key,
                    value: Some(V::default()),
                };
                self.len += 1;
                return self.slots[idx].value.as_mut().expect("just inserted");
            }
            if self.slots[idx].key == key {
                return self.slots[idx].value.as_mut().expect("occupied slot");
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn remove(&mut self, key: &K) -> Option<V> {
        if self.len == 0 {
            return None;
        }
        let k = *key;
        let mask = self.slots.len() - 1;
        let mut idx = self.bucket(k);
        loop {
            if self.slots[idx].value.is_none() {
                return None;
            }
            if self.slots[idx].key == k {
                let removed = self.slots[idx].value.take();
                self.len -= 1;
                // Backward-shift deletion preserves probe chains without tombstones.
                let mut hole = idx;
                let mut cur = (hole + 1) & mask;
                while self.slots[cur].value.is_some() {
                    let ideal = self.bucket(self.slots[cur].key);
                    let dist_cur = cur.wrapping_sub(ideal) & mask;
                    let dist_hole = hole.wrapping_sub(ideal) & mask;
                    if dist_hole < dist_cur {
                        self.slots.swap(hole, cur);
                        hole = cur;
                    }
                    cur = (cur + 1) & mask;
                }
                return removed;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(super) fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        for slot in self.slots.iter_mut() {
            slot.value = None;
        }
        self.len = 0;
    }

    #[cold]
    fn grow(&mut self, dummy_key: K) {
        let new_cap = if self.slots.is_empty() {
            16
        } else {
            self.slots.len() * 2
        };
        let mut next = List::with_capacity(new_cap);
        for _ in 0..new_cap {
            next.push(Slot {
                key: dummy_key,
                value: None,
            });
        }
        let old = std::mem::replace(&mut self.slots, next);
        self.shift = 64 - new_cap.trailing_zeros();
        let mask = new_cap - 1;
        for slot in old {
            if let Some(value) = slot.value {
                let mut idx = self.bucket(slot.key);
                while self.slots[idx].value.is_some() {
                    idx = (idx + 1) & mask;
                }
                self.slots[idx] = Slot {
                    key: slot.key,
                    value: Some(value),
                };
            }
        }
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &K> + '_ {
        self.slots
            .iter()
            .filter_map(|s| s.value.as_ref().map(|_| &s.key))
    }

    pub(super) fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.slots.iter().filter_map(|s| s.value.as_ref())
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (&K, &V)> + '_ {
        self.slots
            .iter()
            .filter_map(|s| s.value.as_ref().map(|v| (&s.key, v)))
    }
}

pub(super) struct AddrIter<'a, K, V> {
    inner: std::slice::Iter<'a, Slot<K, V>>,
}

impl<'a, K, V> Iterator for AddrIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        for slot in self.inner.by_ref() {
            if let Some(ref value) = slot.value {
                return Some((&slot.key, value));
            }
        }
        None
    }
}

impl<'a, K: AddrKey, V> IntoIterator for &'a AddrTable<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = AddrIter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        AddrIter {
            inner: self.slots.as_slice().iter(),
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/addr_table.rs"]
mod tests;
