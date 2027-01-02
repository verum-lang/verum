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
pub trait AddrKey: Copy + Eq {
    /// Convert the key into its canonical `u64` hash input.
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

impl AddrKey for u32 {
    #[inline(always)]
    fn as_u64(self) -> u64 {
        u64::from(self)
    }
}

impl AddrKey for i64 {
    #[inline(always)]
    fn as_u64(self) -> u64 {
        self as u64
    }
}

impl AddrKey for crate::module::FunctionId {
    #[inline(always)]
    fn as_u64(self) -> u64 {
        u64::from(self.0)
    }
}

#[derive(Clone)]
struct Slot<K, V> {
    key: K,
    value: Option<V>,
}

/// Fast open-addressed hash table keyed by `usize` or `u64`.
///
/// Allocates nothing while empty and short-circuits every lookup/removal on
/// `len == 0` in a single branch before hashing.
#[derive(Clone)]
pub struct AddrTable<K: AddrKey, V> {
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

impl<K: AddrKey, V: PartialEq> PartialEq for AddrTable<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().all(|(k, v)| other.get(k) == Some(v))
    }
}

impl<K: AddrKey, V: Eq> Eq for AddrTable<K, V> {}

impl<K: AddrKey, V> AddrTable<K, V> {
    /// Creates an empty table with no backing allocation.
    #[inline]
    pub fn new() -> Self {
        Self {
            slots: List::new(),
            len: 0,
            shift: 64,
        }
    }

    /// Creates an empty table pre-sized for `capacity` entries at `<= 0.7` load.
    pub fn with_capacity(capacity: usize) -> Self
    where
        K: Default,
    {
        if capacity == 0 {
            return Self::new();
        }
        let need = capacity.saturating_mul(10).div_ceil(7).max(16);
        let cap = need.checked_next_power_of_two().unwrap_or(1 << 20);
        let mut slots = List::with_capacity(cap);
        for _ in 0..cap {
            slots.push(Slot {
                key: K::default(),
                value: None,
            });
        }
        Self {
            slots,
            len: 0,
            shift: 64 - cap.trailing_zeros(),
        }
    }

    /// Returns the number of entries in the table.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the table contains no entries.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the number of allocated backing slots (`0` while never grown).
    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline(always)]
    fn bucket(&self, key: K) -> usize {
        let k = key.as_u64();
        let h = (k ^ (k >> 16)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        (h >> self.shift) as usize
    }

    /// Returns a shared reference to the value stored for `key`, if present.
    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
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

    /// Returns a mutable reference to the value stored for `key`, if present.
    #[inline]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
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

    /// Returns `true` if `key` is present in the table.
    #[inline]
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// Inserts `(key, value)` and returns any previously associated value.
    #[inline]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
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

    /// Returns a mutable reference to `key`'s value, inserting `V::default()` if absent.
    pub fn get_or_insert_default(&mut self, key: K) -> &mut V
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

    /// Removes `key` from the table and returns its value, if present.
    #[inline]
    pub fn remove(&mut self, key: &K) -> Option<V> {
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

    /// Removes all entries while retaining backing capacity.
    pub fn clear(&mut self) {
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

    /// Iterates over all occupied keys in the table.
    pub fn keys(&self) -> impl Iterator<Item = &K> + '_ {
        self.slots
            .iter()
            .filter_map(|s| s.value.as_ref().map(|_| &s.key))
    }

    /// Iterates over all occupied values in the table.
    pub fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.slots.iter().filter_map(|s| s.value.as_ref())
    }

    /// Iterates over all `(key, value)` pairs in the table.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> + '_ {
        self.slots
            .iter()
            .filter_map(|s| s.value.as_ref().map(|v| (&s.key, v)))
    }
}

impl<K: AddrKey, V> std::ops::Index<&K> for AddrTable<K, V> {
    type Output = V;

    #[inline]
    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("no entry found for key")
    }
}

/// Borrowing iterator over entries of [`AddrTable`].
pub struct AddrIter<'a, K, V> {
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

/// Fast open-addressed address set backed by [`AddrTable<usize, ()>`].
///
/// Allocates nothing while empty and avoids cryptographic SipHash on hot
/// VM-internal pointer sets (`cbgr_allocations`, `cbgr_mutable_ptrs`).
#[derive(Clone, Default, PartialEq, Eq)]
pub struct AddrSet {
    inner: AddrTable<usize, ()>,
}

impl fmt::Debug for AddrSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl AddrSet {
    /// Creates an empty address set with no backing allocation.
    #[inline]
    pub fn new() -> Self {
        Self {
            inner: AddrTable::new(),
        }
    }

    /// Creates an empty address set pre-sized for `capacity` addresses.
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            inner: AddrTable::with_capacity(capacity),
        }
    }

    /// Returns the number of addresses in the set.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    /// Returns `true` if the set contains no addresses.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    /// Returns `true` if `key` is present in the set.
    #[inline(always)]
    pub fn contains(&self, key: &usize) -> bool {
        self.inner.contains_key(key)
    }

    /// Inserts `key` and returns `true` if it was not already present.
    #[inline]
    pub fn insert(&mut self, key: usize) -> bool {
        self.inner.insert(key, ()).is_none()
    }

    /// Removes `key` and returns `true` if it was present.
    #[inline]
    pub fn remove(&mut self, key: &usize) -> bool {
        self.inner.remove(key).is_some()
    }

    /// Removes all addresses while retaining backing capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.inner.clear();
    }

    /// Iterates over all addresses in the set.
    #[inline]
    pub fn iter(&self) -> AddrSetIter<'_> {
        AddrSetIter {
            inner: self.inner.slots.as_slice().iter(),
        }
    }
}

/// Borrowing iterator over elements of [`AddrSet`].
pub struct AddrSetIter<'a> {
    inner: std::slice::Iter<'a, Slot<usize, ()>>,
}

impl<'a> Iterator for AddrSetIter<'a> {
    type Item = &'a usize;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        for slot in self.inner.by_ref() {
            if slot.value.is_some() {
                return Some(&slot.key);
            }
        }
        None
    }
}

impl<'a> IntoIterator for &'a AddrSet {
    type Item = &'a usize;
    type IntoIter = AddrSetIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/addr_table.rs"]
mod tests;
