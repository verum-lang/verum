//! Copy-on-write collection wrappers backed by `std::sync::Arc`.
//!
//! Used by `TypeContext`, `TypeEnv`, and `ProtocolChecker` so that forking a
//! `PreludeSeed` or `SiblingPrelude` across many sibling modules clones shared
//! stdlib declaration tables in O(1) (atomic refcount bump) while keeping every
//! fork strictly isolated on first write via `Arc::make_mut`.

use std::borrow::Borrow;
use std::hash::Hash;
use std::ops::Deref;
use std::sync::Arc;

use indexmap::IndexMap;
use verum_common::{List, Map, Set};

/// Copy-on-write wrapper around `verum_common::Map<K, V>`.
#[derive(Debug)]
pub struct CowMap<K, V>(Arc<Map<K, V>>);

impl<K, V> Clone for CowMap<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<K: Eq + Hash, V> Default for CowMap<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Eq + Hash, V: PartialEq> PartialEq for CowMap<K, V> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || *self.0 == *other.0
    }
}

impl<K: Eq + Hash, V: Eq> Eq for CowMap<K, V> {}

impl<K, V> Deref for CowMap<K, V> {
    type Target = Map<K, V>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<K, V> From<Map<K, V>> for CowMap<K, V> {
    #[inline]
    fn from(map: Map<K, V>) -> Self {
        Self(Arc::new(map))
    }
}

impl<K: Eq + Hash, V> CowMap<K, V> {
    #[inline]
    pub fn new() -> Self {
        Self(Arc::new(Map::new()))
    }

    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self(Arc::new(Map::with_capacity(capacity)))
    }
}

impl<K: Eq + Hash + Clone, V: Clone> CowMap<K, V> {
    #[inline]
    pub fn make_mut(&mut self) -> &mut Map<K, V> {
        Arc::make_mut(&mut self.0)
    }

    #[inline]
    pub fn clear(&mut self) {
        if !self.0.is_empty() {
            if Arc::strong_count(&self.0) > 1 {
                self.0 = Arc::new(Map::new());
            } else {
                Arc::make_mut(&mut self.0).clear();
            }
        }
    }

    #[inline]
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
        self.make_mut().iter_mut()
    }

    #[inline]
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.make_mut().values_mut()
    }

    #[inline]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.make_mut().insert(key, value)
    }

    #[inline]
    pub fn remove(&mut self, key: &K) -> Option<V> {
        if self.0.contains_key(key) {
            self.make_mut().remove(key)
        } else {
            None
        }
    }

    #[inline]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        if self.0.contains_key(key) {
            self.make_mut().get_mut(key)
        } else {
            None
        }
    }

    #[inline]
    pub fn entry(&mut self, key: K) -> std::collections::hash_map::Entry<'_, K, V> {
        self.make_mut().entry(key)
    }

    #[inline]
    pub fn retain<F>(&mut self, f: F)
    where
        F: FnMut(&K, &mut V) -> bool,
    {
        if !self.0.is_empty() {
            self.make_mut().retain(f);
        }
    }

    #[inline]
    pub fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, iter: I) {
        self.make_mut().extend(iter);
    }
}

impl<'a, K: Eq + Hash, V> IntoIterator for &'a CowMap<K, V> {
    type Item = <&'a Map<K, V> as IntoIterator>::Item;
    type IntoIter = <&'a Map<K, V> as IntoIterator>::IntoIter;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        (&*self.0).into_iter()
    }
}

/// Copy-on-write wrapper around `verum_common::List<T>`.
#[derive(Debug)]
pub struct CowList<T>(Arc<List<T>>);

impl<T> Clone for CowList<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<T> Default for CowList<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T: PartialEq> PartialEq for CowList<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || *self.0 == *other.0
    }
}

impl<T: Eq> Eq for CowList<T> {}

impl<T> Deref for CowList<T> {
    type Target = List<T>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T> From<List<T>> for CowList<T> {
    #[inline]
    fn from(list: List<T>) -> Self {
        Self(Arc::new(list))
    }
}

impl<T> CowList<T> {
    #[inline]
    pub fn new() -> Self {
        Self(Arc::new(List::new()))
    }
}

impl<T: Clone> CowList<T> {
    #[inline]
    pub fn make_mut(&mut self) -> &mut List<T> {
        Arc::make_mut(&mut self.0)
    }

    #[inline]
    pub fn push(&mut self, value: T) {
        self.make_mut().push(value);
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        if self.0.is_empty() {
            None
        } else {
            self.make_mut().pop()
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        if !self.0.is_empty() {
            if Arc::strong_count(&self.0) > 1 {
                self.0 = Arc::new(List::new());
            } else {
                Arc::make_mut(&mut self.0).clear();
            }
        }
    }

    #[inline]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        if index < self.0.len() {
            self.make_mut().get_mut(index)
        } else {
            None
        }
    }

    #[inline]
    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.make_mut().iter_mut()
    }

    #[inline]
    pub fn retain<F>(&mut self, f: F)
    where
        F: FnMut(&T) -> bool,
    {
        if !self.0.is_empty() {
            self.make_mut().retain(f);
        }
    }

    #[inline]
    pub fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.make_mut().extend(iter);
    }
}

impl<'a, T> IntoIterator for &'a CowList<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

/// Copy-on-write wrapper around `indexmap::IndexMap<K, V>`.
#[derive(Debug)]
pub struct CowIndexMap<K, V>(Arc<IndexMap<K, V>>);

impl<K, V> Clone for CowIndexMap<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<K, V> Default for CowIndexMap<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Eq + Hash, V: PartialEq> PartialEq for CowIndexMap<K, V> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || *self.0 == *other.0
    }
}

impl<K, V> Deref for CowIndexMap<K, V> {
    type Target = IndexMap<K, V>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<K, V> CowIndexMap<K, V> {
    #[inline]
    pub fn new() -> Self {
        Self(Arc::new(IndexMap::new()))
    }
}

impl<K: Clone, V: Clone> CowIndexMap<K, V> {
    #[inline]
    pub fn make_mut(&mut self) -> &mut IndexMap<K, V> {
        Arc::make_mut(&mut self.0)
    }

    #[inline]
    pub fn clear(&mut self) {
        if !self.0.is_empty() {
            if Arc::strong_count(&self.0) > 1 {
                self.0 = Arc::new(IndexMap::new());
            } else {
                Arc::make_mut(&mut self.0).clear();
            }
        }
    }

    #[inline]
    pub fn values_mut(&mut self) -> indexmap::map::ValuesMut<'_, K, V> {
        self.make_mut().values_mut()
    }
}

impl<K: Eq + Hash + Clone, V: Clone> CowIndexMap<K, V> {
    #[inline]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.make_mut().insert(key, value)
    }

    #[inline]
    pub fn shift_remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.0.contains_key(key) {
            self.make_mut().shift_remove(key)
        } else {
            None
        }
    }

    #[inline]
    pub fn swap_remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.0.contains_key(key) {
            self.make_mut().swap_remove(key)
        } else {
            None
        }
    }

    #[inline]
    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.0.contains_key(key) {
            self.make_mut().get_mut(key)
        } else {
            None
        }
    }

    #[inline]
    pub fn entry(&mut self, key: K) -> indexmap::map::Entry<'_, K, V> {
        self.make_mut().entry(key)
    }

    #[inline]
    pub fn retain<F>(&mut self, f: F)
    where
        F: FnMut(&K, &mut V) -> bool,
    {
        if !self.0.is_empty() {
            self.make_mut().retain(f);
        }
    }
}

impl<'a, K, V> IntoIterator for &'a CowIndexMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = indexmap::map::Iter<'a, K, V>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

/// Copy-on-write wrapper around `verum_common::Set<T>`.
#[derive(Debug)]
pub struct CowSet<T>(Arc<Set<T>>);

impl<T> Clone for CowSet<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<T: Eq + Hash> Default for CowSet<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Eq + Hash> PartialEq for CowSet<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || *self.0 == *other.0
    }
}

impl<T: Eq + Hash> Eq for CowSet<T> {}

impl<T> Deref for CowSet<T> {
    type Target = Set<T>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T: Eq + Hash> CowSet<T> {
    #[inline]
    pub fn new() -> Self {
        Self(Arc::new(Set::new()))
    }
}

impl<T: Eq + Hash + Clone> CowSet<T> {
    #[inline]
    pub fn make_mut(&mut self) -> &mut Set<T> {
        Arc::make_mut(&mut self.0)
    }

    #[inline]
    pub fn insert(&mut self, value: T) -> bool {
        if self.0.contains(&value) {
            return false;
        }
        self.make_mut().insert(value)
    }

    #[inline]
    pub fn remove(&mut self, value: &T) -> bool {
        if self.0.contains(value) {
            self.make_mut().remove(value)
        } else {
            false
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        if !self.0.is_empty() {
            if Arc::strong_count(&self.0) > 1 {
                self.0 = Arc::new(Set::new());
            } else {
                Arc::make_mut(&mut self.0).clear();
            }
        }
    }

    #[inline]
    pub fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.make_mut().extend(iter);
    }
}
