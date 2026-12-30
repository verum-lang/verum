//! A function registry with mutation-safe indexes of names, function IDs,
//! constants, and variant constructors, plus O(1) copy-on-write sharing of a
//! read-only base registry across bootstrap/parallel compilation units.
//!
//! Indexes select candidate names. Resolution reads the live entries so that
//! local overrides and updated arities take precedence over inherited metadata.

use super::FunctionInfo;
use crate::module::FunctionId;
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap, HashSet, btree_set, hash_map};
use std::hash::Hash;
use std::iter::Peekable;
use std::ops::{Bound, Index};
use std::sync::{Arc, OnceLock};
use verum_common::{List, Map, Set};

/// Maps visible names to function metadata for one compilation unit.
/// Local edits can shadow or hide names in an immutable shared base.
/// Several names may refer to the same function ID.
#[derive(Clone, Debug, Default)]
pub struct FunctionRegistry {
    /// Optional immutable shared base registry.
    /// Invariant: when `Some(base)`, `base.base.is_none()`,
    /// `base.removed.is_empty()`, `base.identity_index_ready == true`, and
    /// `base.dirty_identity_names.is_empty()`.
    base: Option<Arc<FunctionRegistry>>,
    /// Local entries (new keys or shadowed overrides of keys in `base`).
    entries: HashMap<String, FunctionInfo>,
    /// Keys present in `base` that were explicitly removed in this overlay.
    /// Always disjoint from `entries.keys()`.
    removed: HashSet<String>,
    /// Number of keys currently in `entries` that also exist in `base.entries`.
    shadowed_count: usize,
    /// Forward sorted index of keys in `self.entries` for O(log F + k) prefix
    /// lookups and deterministic sorted mount/glob iteration.
    ordered_names: BTreeSet<String>,
    /// Reversed sorted index of keys in `self.entries` for suffix matching.
    reversed_names: BTreeSet<String>,
    /// Keys in `self.entries` whose `FunctionInfo::is_const` is true.
    const_names: HashSet<String>,
    /// Variant keys in `self.entries` grouped by `parent_type_name`.
    variant_parents: HashMap<String, HashSet<String>>,
    /// Identity index over `self.entries` only (never duplicates `base`).
    identity_names: Map<FunctionId, Set<String>>,
    dirty_identity_names: Map<String, Option<FunctionId>>,
    identity_index_ready: bool,
    /// Exact for the visible snapshot when initialized. An initialized None
    /// means the registry contains no non-sentinel IDs.
    max_non_sentinel_id: OnceLock<Option<u32>>,
}

fn remove_identity_name(index: &mut Map<FunctionId, Set<String>>, id: FunctionId, name: &String) {
    if let Some(names) = index.get_mut(&id) {
        names.remove(name);
        if names.is_empty() {
            index.remove(&id);
        }
    }
}

fn add_variant_parent(
    variant_parents: &mut HashMap<String, HashSet<String>>,
    name: &str,
    info: &FunctionInfo,
) {
    if info.variant_tag.is_some()
        && let Some(parent) = &info.parent_type_name
    {
        variant_parents
            .entry(parent.clone())
            .or_default()
            .insert(name.to_owned());
    }
}

fn remove_variant_parent(
    variant_parents: &mut HashMap<String, HashSet<String>>,
    name: &str,
    info: &FunctionInfo,
) {
    if info.variant_tag.is_some()
        && let Some(parent) = &info.parent_type_name
        && let Some(keys) = variant_parents.get_mut(parent.as_str())
    {
        keys.remove(name);
        if keys.is_empty() {
            variant_parents.remove(parent.as_str());
        }
    }
}

fn reversed(name: &str) -> String {
    name.chars().rev().collect()
}

/// Zero-allocation sorted prefix iterator over local overlay + optional shared base.
pub struct MergedPrefixIter<'a> {
    prefix: &'a str,
    local: Peekable<btree_set::Range<'a, String>>,
    base: Option<Peekable<btree_set::Range<'a, String>>>,
    removed: &'a HashSet<String>,
}

impl<'a> MergedPrefixIter<'a> {
    fn peek_local(&mut self) -> Option<&'a String> {
        self.local
            .peek()
            .copied()
            .filter(|name| name.starts_with(self.prefix))
    }

    fn peek_base(&mut self) -> Option<&'a String> {
        let base = self.base.as_mut()?;
        loop {
            let candidate = base.peek().copied()?;
            if !candidate.starts_with(self.prefix) {
                return None;
            }
            if self.removed.contains(candidate) {
                base.next();
                continue;
            }
            return Some(candidate);
        }
    }
}

impl<'a> Iterator for MergedPrefixIter<'a> {
    type Item = &'a String;

    fn next(&mut self) -> Option<Self::Item> {
        let l = self.peek_local();
        let b = self.peek_base();
        match (l, b) {
            (Some(lv), Some(bv)) => match lv.cmp(bv) {
                Ordering::Less => self.local.next(),
                Ordering::Greater => self.base.as_mut().unwrap().next(),
                Ordering::Equal => {
                    self.base.as_mut().unwrap().next();
                    self.local.next()
                }
            },
            (Some(_), None) => self.local.next(),
            (None, Some(_)) => self.base.as_mut().unwrap().next(),
            (None, None) => None,
        }
    }
}

/// Iterator over all live `(name, info)` pairs across local overlay + optional base.
pub struct FunctionRegistryIter<'a> {
    local: hash_map::Iter<'a, String, FunctionInfo>,
    base: Option<hash_map::Iter<'a, String, FunctionInfo>>,
    local_map: &'a HashMap<String, FunctionInfo>,
    removed: &'a HashSet<String>,
}

impl<'a> Iterator for FunctionRegistryIter<'a> {
    type Item = (&'a String, &'a FunctionInfo);

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(item) = self.local.next() {
            return Some(item);
        }
        let base = self.base.as_mut()?;
        for (k, v) in base.by_ref() {
            if !self.local_map.contains_key(k) && !self.removed.contains(k) {
                return Some((k, v));
            }
        }
        None
    }
}

impl FunctionRegistry {
    /// Create an empty registry with its function ID index ready for insertion.
    pub fn new() -> Self {
        Self {
            identity_index_ready: true,
            ..Self::default()
        }
    }

    /// Ensure this registry is flat and has an up-to-date identity index so it
    /// can be shared via `Arc<FunctionRegistry>` as a zero-copy COW base.
    pub fn prepare_shared_base(&mut self) {
        if self.base.is_some() {
            self.flatten_base();
        }
        self.refresh_identity_index();
        // Resolve once here, before parallel consumers share this snapshot.
        let _ = self.max_non_sentinel_id();
    }

    /// O(1) after preparation or the first read of an unchanged snapshot.
    pub fn max_non_sentinel_id(&self) -> Option<u32> {
        const SENTINEL_THRESHOLD: u32 = u32::MAX / 4;
        *self.max_non_sentinel_id.get_or_init(|| {
            if self.is_prepared_shared_base() {
                return self
                    .identity_names
                    .keys()
                    .map(|id| id.0)
                    .filter(|&id| id < SENTINEL_THRESHOLD)
                    .max();
            }
            if let Some(base) = &self.base
                && self.entries.is_empty()
                && self.removed.is_empty()
            {
                return base.max_non_sentinel_id();
            }
            // The ID index can still include stale aliases after handing out
            // mutable references. Overlays can also hide inherited maxima.
            self.values()
                .map(|info| info.id.0)
                .filter(|&id| id < SENTINEL_THRESHOLD)
                .max()
        })
    }

    /// True if this registry satisfies all invariants for `with_base`.
    pub fn is_prepared_shared_base(&self) -> bool {
        self.base.is_none()
            && self.removed.is_empty()
            && self.identity_index_ready
            && self.dirty_identity_names.is_empty()
    }

    /// Create an O(1) copy-on-write overlay backed by a prepared shared base.
    pub fn with_base(base: Arc<FunctionRegistry>) -> Self {
        assert!(
            base.is_prepared_shared_base(),
            "FunctionRegistry::with_base requires prepare_shared_base() first"
        );
        Self {
            base: Some(base),
            identity_index_ready: true,
            ..Self::default()
        }
    }

    /// Count visible names, counting a local override only once.
    pub fn len(&self) -> usize {
        let base_len = self.base.as_ref().map_or(0, |b| b.entries.len());
        base_len + self.entries.len() - self.shadowed_count - self.removed.len()
    }

    /// Return whether the registry has no visible local or inherited names.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Look up an exact name locally, then in the base unless it was removed.
    pub fn get<Q>(&self, name: &Q) -> Option<&FunctionInfo>
    where
        String: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if let Some(info) = self.entries.get(name) {
            return Some(info);
        }
        if let Some(base) = &self.base
            && !self.removed.contains(name)
        {
            return base.entries.get(name);
        }
        None
    }

    /// Return the stored name and metadata for the visible binding of a borrowed key.
    pub fn get_key_value<Q>(&self, name: &Q) -> Option<(&String, &FunctionInfo)>
    where
        String: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if let Some(kv) = self.entries.get_key_value(name) {
            return Some(kv);
        }
        if let Some(base) = &self.base
            && !self.removed.contains(name)
        {
            return base.entries.get_key_value(name);
        }
        None
    }

    /// Check whether an exact name resolves to a visible binding.
    pub fn contains_key<Q>(&self, name: &Q) -> bool
    where
        String: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.get(name).is_some()
    }

    /// Visit local bindings first, then unshadowed and unremoved base entries.
    /// The order within each group is unspecified.
    pub fn iter(&self) -> FunctionRegistryIter<'_> {
        FunctionRegistryIter {
            local: self.entries.iter(),
            base: self.base.as_ref().map(|b| b.entries.iter()),
            local_map: &self.entries,
            removed: &self.removed,
        }
    }

    /// Visit each visible name once in [`Self::iter`] order.
    pub fn keys(&self) -> impl Iterator<Item = &String> {
        self.iter().map(|(k, _)| k)
    }

    /// Visit metadata once per visible name, including aliases of the same function.
    pub fn values(&self) -> impl Iterator<Item = &FunctionInfo> {
        self.iter().map(|(_, v)| v)
    }

    /// Iterate only the locally added/modified entries (excluding unmodified
    /// entries inherited from `base`).
    pub fn local_iter(&self) -> hash_map::Iter<'_, String, FunctionInfo> {
        self.entries.iter()
    }

    /// Materialize a standalone `HashMap` snapshot of all live entries.
    pub fn to_map(&self) -> HashMap<String, FunctionInfo> {
        if self.base.is_none() {
            return self.entries.clone();
        }
        let mut out = HashMap::with_capacity(self.len());
        for (k, v) in self.iter() {
            out.insert(k.clone(), v.clone());
        }
        out
    }

    /// True iff any registered key starts with `prefix` — O(log F).
    pub fn has_prefix(&self, prefix: &str) -> bool {
        if self
            .ordered_names
            .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
            .next()
            .is_some_and(|name| name.starts_with(prefix))
        {
            return true;
        }
        if let Some(base) = &self.base {
            return base
                .ordered_names
                .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
                .take_while(|name| name.starts_with(prefix))
                .any(|name| !self.removed.contains(name));
        }
        false
    }

    /// Sorted iterator over every registered key starting with `prefix` — O(log F + k).
    pub fn names_starting_with<'a>(&'a self, prefix: &'a str) -> MergedPrefixIter<'a> {
        MergedPrefixIter {
            prefix,
            local: self
                .ordered_names
                .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
                .peekable(),
            base: self.base.as_ref().map(|b| {
                b.ordered_names
                    .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
                    .peekable()
            }),
            removed: &self.removed,
        }
    }

    fn local_names_ending_in<'a>(&'a self, suffix: &str) -> impl Iterator<Item = String> + use<'a> {
        let prefix = reversed(suffix);
        self.reversed_names
            .range(prefix.clone()..)
            .take_while(move |name| name.starts_with(&prefix))
            .map(|name| reversed(name))
    }

    fn base_names_ending_in<'a>(&'a self, suffix: &str) -> Vec<String> {
        let Some(base) = &self.base else {
            return Vec::new();
        };
        let prefix = reversed(suffix);
        base.reversed_names
            .range(prefix.clone()..)
            .take_while(move |name| name.starts_with(&prefix))
            .map(|name| reversed(name))
            .filter(|name| !self.entries.contains_key(name) && !self.removed.contains(name))
            .collect()
    }

    /// Live entries whose complete key ends in the literal suffix. Callers
    /// select the separator and retain their own overload and ranking rules.
    pub fn entries_ending_in<'a>(
        &'a self,
        suffix: &str,
    ) -> impl Iterator<Item = (&'a String, &'a FunctionInfo)> + use<'a> {
        let local_iter = self.local_names_ending_in(suffix).map(|name| {
            self.entries
                .get_key_value(&name)
                .expect("every local indexed name has a live function entry")
        });
        let base_names = self.base_names_ending_in(suffix);
        let base_ref = self.base.as_deref();
        let base_iter = base_names.into_iter().map(move |name| {
            base_ref
                .expect("base_names non-empty implies base is Some")
                .entries
                .get_key_value(&name)
                .expect("every base indexed name has a live function entry")
        });
        local_iter.chain(base_iter)
    }

    /// Exactly the sorted, deduplicated keys ending in `.{suffix}` or
    /// `::{suffix}`. This includes compound suffixes and overload spellings.
    pub fn qualified_suffix_candidates(&self, suffix: &str) -> Vec<String> {
        self.qualified_suffix_candidates_with_forms(suffix, suffix)
    }

    /// As above, with independently supplied dotted and colon forms. Qualified
    /// call lookup already normalizes its dotted form before suffix matching.
    pub fn qualified_suffix_candidates_with_forms(&self, dotted: &str, colon: &str) -> Vec<String> {
        let mut candidates = Vec::new();
        for suffix in [format!(".{dotted}"), format!("::{colon}")] {
            candidates.extend(self.local_names_ending_in(&suffix));
            candidates.extend(self.base_names_ending_in(&suffix));
        }
        candidates.sort();
        candidates.dedup();
        candidates
    }

    /// O(1) lookup of a live `FunctionInfo` by its `FunctionId`.
    pub fn lookup_by_id(&self, id: FunctionId) -> Option<&FunctionInfo> {
        if !self.identity_index_ready {
            return self.values().find(|info| info.id == id);
        }
        for name in self.dirty_identity_names.keys() {
            if let Some(info) = self.entries.get(name)
                && info.id == id
            {
                return Some(info);
            }
        }
        if let Some(names) = self.identity_names.get(&id) {
            for name in names {
                if let Some(info) = self.entries.get(name)
                    && info.id == id
                {
                    return Some(info);
                }
            }
        }
        if let Some(base) = &self.base
            && let Some(names) = base.identity_names.get(&id)
        {
            for name in names {
                if !self.entries.contains_key(name)
                    && !self.removed.contains(name)
                    && let Some(info) = base.entries.get(name)
                    && info.id == id
                {
                    return Some(info);
                }
            }
        }
        None
    }

    /// O(k) lookup of all live `(name, info)` aliases currently bound to `id`.
    pub fn entries_for_id(&self, id: FunctionId) -> Vec<(&String, &FunctionInfo)> {
        if !self.identity_index_ready {
            return self.iter().filter(|(_, info)| info.id == id).collect();
        }
        let mut out = Vec::new();
        if let Some(names) = self.identity_names.get(&id) {
            for name in names {
                if !self.dirty_identity_names.contains_key(name)
                    && let Some((k, info)) = self.entries.get_key_value(name)
                    && info.id == id
                {
                    out.push((k, info));
                }
            }
        }
        for name in self.dirty_identity_names.keys() {
            if let Some((k, info)) = self.entries.get_key_value(name)
                && info.id == id
            {
                out.push((k, info));
            }
        }
        if let Some(base) = &self.base
            && let Some(names) = base.identity_names.get(&id)
        {
            for name in names {
                if !self.entries.contains_key(name)
                    && !self.removed.contains(name)
                    && let Some((k, info)) = base.entries.get_key_value(name)
                    && info.id == id
                {
                    out.push((k, info));
                }
            }
        }
        out
    }

    /// Iterate all live `is_const == true` entries in O(#consts) instead of O(F).
    pub fn const_entries(&self) -> Vec<(&String, &FunctionInfo)> {
        let mut out = Vec::new();
        for name in &self.const_names {
            if let Some((k, info)) = self.entries.get_key_value(name)
                && info.is_const
            {
                out.push((k, info));
            }
        }
        if let Some(base) = &self.base {
            for name in &base.const_names {
                if !self.entries.contains_key(name)
                    && !self.removed.contains(name)
                    && let Some((k, info)) = base.entries.get_key_value(name)
                    && info.is_const
                {
                    out.push((k, info));
                }
            }
        }
        out
    }

    /// O(1) check whether any live variant constructor belongs to `parent_type`.
    pub fn has_variants_for_parent(&self, parent_type: &str) -> bool {
        if let Some(keys) = self.variant_parents.get(parent_type)
            && !keys.is_empty()
        {
            return true;
        }
        if let Some(base) = &self.base
            && let Some(keys) = base.variant_parents.get(parent_type)
        {
            return keys
                .iter()
                .any(|k| !self.entries.contains_key(k) && !self.removed.contains(k));
        }
        false
    }

    /// O(#variants of `parent_type`) removal of all variant constructors for a type.
    pub fn remove_variants_for_parent(&mut self, parent_type: &str) -> usize {
        let mut keys = Vec::new();
        if let Some(local_keys) = self.variant_parents.get(parent_type) {
            keys.extend(local_keys.iter().cloned());
        }
        if let Some(base) = &self.base
            && let Some(base_keys) = base.variant_parents.get(parent_type)
        {
            for k in base_keys {
                if !self.entries.contains_key(k) && !self.removed.contains(k) {
                    keys.push(k.clone());
                }
            }
        }
        let mut removed = 0;
        for k in keys {
            if self.remove(&k).is_some() {
                removed += 1;
            }
        }
        removed
    }

    /// Copy-on-write materialize a single live `base` key into `self.entries`.
    fn cow_from_base(&mut self, name: &str) -> bool {
        if self.entries.contains_key(name) || self.removed.contains(name) {
            return false;
        }
        let Some((key, info)) = self
            .base
            .as_ref()
            .and_then(|b| b.entries.get_key_value(name))
            .map(|(k, v)| (k.clone(), v.clone()))
        else {
            return false;
        };
        self.ordered_names.insert(key.clone());
        self.reversed_names.insert(reversed(&key));
        if info.is_const {
            self.const_names.insert(key.clone());
        }
        add_variant_parent(&mut self.variant_parents, &key, &info);
        if self.identity_index_ready {
            self.identity_names
                .entry(info.id)
                .or_default()
                .insert(key.clone());
        }
        self.shadowed_count += 1;
        self.entries.insert(key, info);
        true
    }

    /// Insert `info` only if `name` is not already live (avoids COW-cloning an
    /// existing `base` entry just to discard the returned `&mut FunctionInfo`).
    pub fn insert_if_absent(
        &mut self,
        name: String,
        default: impl FnOnce() -> FunctionInfo,
    ) -> bool {
        if self.contains_key(&name) {
            return false;
        }
        self.insert(name, default());
        true
    }

    /// Bind a name locally and return its previous visible metadata, if any.
    /// Reinserting a removed name makes the new binding visible again.
    pub fn insert(&mut self, name: String, info: FunctionInfo) -> Option<FunctionInfo> {
        self.max_non_sentinel_id.take();
        if self.identity_index_ready {
            let old = self
                .dirty_identity_names
                .remove(&name)
                .unwrap_or_else(|| self.entries.get(&name).map(|info| info.id));
            if let Some(id) = old {
                remove_identity_name(&mut self.identity_names, id, &name);
            }
            self.identity_names
                .entry(info.id)
                .or_default()
                .insert(name.clone());
        }
        let is_const = info.is_const;
        match self.entries.entry(name) {
            hash_map::Entry::Occupied(mut entry) => {
                let key = entry.key().clone();
                if is_const {
                    self.const_names.insert(key.clone());
                } else {
                    self.const_names.remove(&key);
                }
                let prev = entry.insert(info);
                remove_variant_parent(&mut self.variant_parents, &key, &prev);
                if let Some(cur) = self.entries.get(&key) {
                    add_variant_parent(&mut self.variant_parents, &key, cur);
                }
                Some(prev)
            }
            hash_map::Entry::Vacant(entry) => {
                let key = entry.key().clone();
                self.ordered_names.insert(key.clone());
                self.reversed_names.insert(reversed(&key));
                if is_const {
                    self.const_names.insert(key.clone());
                }
                add_variant_parent(&mut self.variant_parents, &key, &info);
                entry.insert(info);
                if let Some(base) = &self.base
                    && let Some(base_info) = base.entries.get(&key)
                {
                    self.shadowed_count += 1;
                    if self.removed.remove(&key) {
                        None
                    } else {
                        Some(base_info.clone())
                    }
                } else {
                    None
                }
            }
        }
    }

    /// Remove a visible binding and return its metadata. Removing an override
    /// also hides the inherited binding until the name is inserted again.
    pub fn remove<Q>(&mut self, name: &Q) -> Option<FunctionInfo>
    where
        String: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.max_non_sentinel_id.take();
        if let Some((key, info)) = self.entries.remove_entry(name) {
            self.ordered_names.remove::<str>(key.as_str());
            self.reversed_names.remove::<str>(&reversed(&key));
            self.const_names.remove::<str>(key.as_str());
            remove_variant_parent(&mut self.variant_parents, &key, &info);
            let indexed = self
                .dirty_identity_names
                .remove(&key)
                .unwrap_or(Some(info.id));
            if let Some(id) = indexed {
                remove_identity_name(&mut self.identity_names, id, &key);
            }
            if self
                .base
                .as_ref()
                .is_some_and(|b| b.entries.contains_key::<str>(key.as_str()))
            {
                self.shadowed_count -= 1;
                self.removed.insert(key);
            }
            return Some(info);
        }
        if let Some(base) = &self.base
            && !self.removed.contains(name)
            && let Some((base_key, base_info)) = base.entries.get_key_value(name)
        {
            self.removed.insert(base_key.clone());
            return Some(base_info.clone());
        }
        None
    }

    /// Detach the shared base and clear all local bindings and indexes.
    pub fn clear(&mut self) {
        self.max_non_sentinel_id.take();
        self.base = None;
        self.entries.clear();
        self.removed.clear();
        self.shadowed_count = 0;
        self.ordered_names.clear();
        self.reversed_names.clear();
        self.const_names.clear();
        self.variant_parents.clear();
        self.identity_names.clear();
        self.dirty_identity_names.clear();
        self.identity_index_ready = true;
    }

    /// Access a name for insertion or mutation. A visible inherited entry is
    /// copied into the overlay, while a previously removed name is vacant.
    pub fn entry(&mut self, name: String) -> FunctionRegistryEntry<'_> {
        self.max_non_sentinel_id.take();
        if !self.entries.contains_key(&name) {
            self.cow_from_base(&name);
        }
        self.note_identity_mutation(&name);
        let in_base = self
            .base
            .as_ref()
            .is_some_and(|b| b.entries.contains_key(&name));
        FunctionRegistryEntry {
            entry: self.entries.entry(name),
            ordered_names: &mut self.ordered_names,
            reversed_names: &mut self.reversed_names,
            const_names: &mut self.const_names,
            variant_parents: &mut self.variant_parents,
            removed: &mut self.removed,
            shadowed_count: &mut self.shadowed_count,
            in_base,
        }
    }

    /// Borrow the visible metadata for mutation, copying an inherited binding
    /// locally first. Arity lookups observe changes to `param_count` immediately.
    pub fn get_mut<Q>(&mut self, name: &Q) -> Option<&mut FunctionInfo>
    where
        String: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.max_non_sentinel_id.take();
        if !self.entries.contains_key(name)
            && let Some(base) = &self.base
            && !self.removed.contains(name)
            && let Some(base_key) = base.entries.get_key_value(name).map(|(k, _)| k.clone())
        {
            self.cow_from_base(&base_key);
        }
        if self.identity_index_ready
            && let Some((key, info)) = self.entries.get_key_value(name)
        {
            self.dirty_identity_names
                .entry(key.clone())
                .or_insert(Some(info.id));
        }
        self.entries.get_mut(name)
    }

    fn flatten_base(&mut self) {
        let Some(base) = self.base.take() else {
            return;
        };
        self.max_non_sentinel_id.take();
        let extra = base
            .entries
            .len()
            .saturating_sub(self.shadowed_count + self.removed.len());
        self.entries.reserve(extra);
        for (k, v) in &base.entries {
            if self.entries.contains_key(k) || self.removed.contains(k) {
                continue;
            }
            self.ordered_names.insert(k.clone());
            self.reversed_names.insert(reversed(k));
            if v.is_const {
                self.const_names.insert(k.clone());
            }
            add_variant_parent(&mut self.variant_parents, k, v);
            if self.identity_index_ready {
                self.identity_names
                    .entry(v.id)
                    .or_default()
                    .insert(k.clone());
            }
            self.entries.insert(k.clone(), v.clone());
        }
        self.removed.clear();
        self.shadowed_count = 0;
    }

    /// Materialize inherited bindings and iterate over all visible values
    /// mutably. The function ID index will need to be rebuilt.
    pub fn values_mut(&mut self) -> hash_map::ValuesMut<'_, String, FunctionInfo> {
        self.flatten_base();
        self.invalidate_identity_index();
        self.entries.values_mut()
    }

    /// Materialize the visible bindings and keep only those for which the
    /// callback returns true. The callback may update each binding's metadata.
    pub fn retain(&mut self, mut keep: impl FnMut(&String, &mut FunctionInfo) -> bool) {
        self.flatten_base();
        self.invalidate_identity_index();
        let ordered = &mut self.ordered_names;
        let names = &mut self.reversed_names;
        let consts = &mut self.const_names;
        let variants = &mut self.variant_parents;
        self.entries.retain(|name, info| {
            if keep(name, info) {
                true
            } else {
                ordered.remove(name.as_str());
                names.remove(&reversed(name));
                consts.remove(name.as_str());
                remove_variant_parent(variants, name, info);
                false
            }
        });
    }

    /// Shrink the local entry table toward `min_capacity` without growing it
    /// or changing the shared base and auxiliary indexes.
    pub fn shrink_to(&mut self, min_capacity: usize) {
        self.entries.shrink_to(min_capacity);
    }

    fn note_identity_mutation(&mut self, name: &str) {
        if self.identity_index_ready {
            self.dirty_identity_names
                .entry(name.to_owned())
                .or_insert_with(|| self.entries.get(name).map(|info| info.id));
        }
    }

    fn invalidate_identity_index(&mut self) {
        self.max_non_sentinel_id.take();
        self.identity_index_ready = false;
        self.identity_names.clear();
        self.dirty_identity_names.clear();
    }

    fn refresh_identity_index(&mut self) {
        if !self.identity_index_ready {
            for (name, info) in &self.entries {
                self.identity_names
                    .entry(info.id)
                    .or_default()
                    .insert(name.clone());
            }
            self.identity_index_ready = true;
        }
        for (name, old) in self.dirty_identity_names.drain() {
            let current = self.entries.get(&name).map(|info| info.id);
            if old == current {
                continue;
            }
            if let Some(id) = old {
                remove_identity_name(&mut self.identity_names, id, &name);
            }
            if let Some(id) = current {
                self.identity_names.entry(id).or_default().insert(name);
            }
        }
    }

    /// Update exactly the live aliases of an identity, without scanning the
    /// whole registry for every completed body. An update may itself change
    /// the ID; point and bulk mutation APIs preserve the same index contract.
    pub fn update_by_id(&mut self, id: FunctionId, mut update: impl FnMut(&mut FunctionInfo)) {
        self.update_by_id_with(id, (), |info, ()| update(info));
    }

    /// Apply an owned fact once per live alias. Freeze the set of names
    /// before the first mutation, since callbacks may rebind the identity.
    /// The last alias takes the original payload even for a shared base.
    pub(in crate::codegen) fn update_by_id_with<T: Clone>(
        &mut self,
        id: FunctionId,
        payload: T,
        mut update: impl FnMut(&mut FunctionInfo, T),
    ) {
        self.refresh_identity_index();
        let mut names: List<String> = self
            .identity_names
            .get(&id)
            .map(|set| set.iter().cloned().collect())
            .unwrap_or_default();
        if let Some(base) = &self.base
            && let Some(base_names) = base.identity_names.get(&id)
        {
            for name in base_names {
                if !self.entries.contains_key(name) && !self.removed.contains(name) {
                    names.push(name.clone());
                }
            }
        }
        let Some(last) = names.pop() else {
            return;
        };
        // Invalidate before the first callback, including a partial update
        // that unwinds before the identity index can be refreshed.
        self.max_non_sentinel_id.take();
        let mut apply = |name: String, value: T| {
            if !self.entries.contains_key(&name) {
                self.cow_from_base(&name);
            }
            let info = self
                .entries
                .get_mut(&name)
                .expect("indexed alias has a live declaration");
            debug_assert_eq!(info.id, id);
            // Reuse the snapshot key. Record the old identity before calling
            // user code, including when the update unwinds.
            self.dirty_identity_names.insert(name, Some(id));
            update(info, value);
        };
        for name in names {
            apply(name, payload.clone());
        }
        apply(last, payload);
        self.refresh_identity_index();
    }
}

impl Index<&str> for FunctionRegistry {
    type Output = FunctionInfo;

    fn index(&self, key: &str) -> &Self::Output {
        self.get(key).expect("no entry found for key")
    }
}

impl Index<&String> for FunctionRegistry {
    type Output = FunctionInfo;

    fn index(&self, key: &String) -> &Self::Output {
        self.get(key.as_str()).expect("no entry found for key")
    }
}

impl<'a> IntoIterator for &'a FunctionRegistry {
    type Item = (&'a String, &'a FunctionInfo);
    type IntoIter = FunctionRegistryIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl Extend<(String, FunctionInfo)> for FunctionRegistry {
    fn extend<T: IntoIterator<Item = (String, FunctionInfo)>>(&mut self, entries: T) {
        for (name, info) in entries {
            self.insert(name, info);
        }
    }
}

impl FromIterator<(String, FunctionInfo)> for FunctionRegistry {
    fn from_iter<T: IntoIterator<Item = (String, FunctionInfo)>>(entries: T) -> Self {
        let mut registry = Self::new();
        registry.extend(entries);
        registry
    }
}

impl From<HashMap<String, FunctionInfo>> for FunctionRegistry {
    fn from(entries: HashMap<String, FunctionInfo>) -> Self {
        let ordered_names = entries.keys().cloned().collect();
        let reversed_names = entries.keys().map(|name| reversed(name)).collect();
        let mut const_names = HashSet::new();
        let mut variant_parents = HashMap::new();
        for (name, info) in &entries {
            if info.is_const {
                const_names.insert(name.clone());
            }
            add_variant_parent(&mut variant_parents, name, info);
        }
        Self {
            entries,
            ordered_names,
            reversed_names,
            const_names,
            variant_parents,
            ..Self::default()
        }
    }
}

/// Entry insertion updates the index only when a value is actually inserted.
/// An unused vacant entry or a panicking value factory leaves both unchanged.
pub struct FunctionRegistryEntry<'a> {
    entry: hash_map::Entry<'a, String, FunctionInfo>,
    ordered_names: &'a mut BTreeSet<String>,
    reversed_names: &'a mut BTreeSet<String>,
    const_names: &'a mut HashSet<String>,
    variant_parents: &'a mut HashMap<String, HashSet<String>>,
    removed: &'a mut HashSet<String>,
    shadowed_count: &'a mut usize,
    in_base: bool,
}

impl<'a> FunctionRegistryEntry<'a> {
    /// Borrow the entry's name, including when the entry is vacant.
    pub fn key(&self) -> &String {
        self.entry.key()
    }

    /// Return the existing metadata or insert and return `default` if vacant.
    pub fn or_insert(self, default: FunctionInfo) -> &'a mut FunctionInfo {
        self.or_insert_with(|| default)
    }

    /// Return a mutable binding, calling `default` only for a vacant entry.
    pub fn or_insert_with(self, default: impl FnOnce() -> FunctionInfo) -> &'a mut FunctionInfo {
        self.or_insert_with_key(|_| default())
    }

    /// For a vacant entry, pass its stored name to the factory before updating
    /// the indexes. Return the existing or newly inserted metadata.
    pub fn or_insert_with_key(
        self,
        default: impl FnOnce(&String) -> FunctionInfo,
    ) -> &'a mut FunctionInfo {
        match self.entry {
            hash_map::Entry::Occupied(entry) => entry.into_mut(),
            hash_map::Entry::Vacant(entry) => {
                let info = default(entry.key());
                let key = entry.key().clone();
                self.ordered_names.insert(key.clone());
                self.reversed_names.insert(reversed(&key));
                if info.is_const {
                    self.const_names.insert(key.clone());
                }
                add_variant_parent(self.variant_parents, &key, &info);
                if self.in_base {
                    self.removed.remove(&key);
                    *self.shadowed_count += 1;
                }
                entry.insert(info)
            }
        }
    }

    /// Return the binding, inserting default function metadata only if vacant.
    pub fn or_default(self) -> &'a mut FunctionInfo {
        self.or_insert_with(FunctionInfo::default)
    }

    /// Apply `modify` only to an occupied entry and return the entry for chaining.
    pub fn and_modify(mut self, modify: impl FnOnce(&mut FunctionInfo)) -> Self {
        if let hash_map::Entry::Occupied(entry) = &mut self.entry {
            modify(entry.get_mut());
        }
        self
    }
}
