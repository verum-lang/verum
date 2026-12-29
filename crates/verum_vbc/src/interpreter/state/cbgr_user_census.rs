//! Per-interpreter traffic for header-backed CBGR user blocks. No pointer
//! escapes this observer and no allocation decision depends on its records.
use super::InterpreterState;
use indexmap::IndexMap;
use serde::Serialize;
use verum_common::layout::ALLOCATION_HEADER_SIZE;

// Bound history as well as live registrations. Losing a tombstone would
// silently reclassify a second release as an unknown address.
const MAX_ADDRESSES: usize = 524_288;

/// Requested user payload only. Excludes header, alignment slack, managed
/// objects, headerless legacy allocations and independent OS mappings.
#[derive(Clone, Copy, Debug, Default, Serialize)]
pub struct CbgrUserCensus {
    /// Coverage and reconciliation, independent of rejected attempts.
    pub complete: bool,
    /// Total user bytes allocated since the last state reset.
    pub issued_bytes: u64,
    /// Successful user allocations.
    pub issued_count: u64,
    /// Payload bytes whose blocks were physically freed.
    pub retired_bytes: u64,
    /// Completed physical frees, excluding invalidation alone.
    pub retired_count: u64,
    /// Outstanding payload bytes.
    pub live_bytes: u64,
    /// Outstanding blocks.
    pub live_count: u64,
    /// Maximum simultaneous payload bytes, including overlap on resize.
    pub peak_bytes: u64,
    /// Maximum simultaneous blocks.
    pub peak_count: u64,
    /// Independent sum from the VM's live bridge index.
    pub indexed_bytes: u64,
    /// Number of entries in that index.
    pub indexed_count: u64,
    /// Calls to cbgr_user_deallocate, including early returns.
    pub release_attempts: u64,
    /// Null arguments, permitted as no-ops.
    pub null_releases: u64,
    /// Non-null addresses never issued in this observation.
    pub unknown_releases: u64,
    /// Already retired addresses without an intervening issue.
    pub double_releases: u64,
    /// Retired addresses subsequently issued for a new block.
    pub address_reuses: u64,
    /// Events whose identity could not be tracked within the bound.
    pub dropped: u64,
    /// Broken identities, arithmetic, or registry disagreement.
    pub mismatches: u64,
    /// Outstanding blocks at the last reset, never credited as frees.
    pub live_at_reset: u64,
}

/// A nonzero value is the size of the latest live issue. A zero value is a
/// tombstone. The underlying release ABI supplies only an address, so after
/// reuse we cannot tell a stale pointer from the new owner's pointer.
#[derive(Default)]
pub(in crate::interpreter) struct Ledger {
    sizes: IndexMap<usize, usize>,
    totals: CbgrUserCensus,
}

impl Ledger {
    pub(super) fn reset(&mut self) {
        self.sizes.clear();
        self.totals = CbgrUserCensus {
            live_at_reset: self.totals.live_count,
            ..Default::default()
        };
    }

    pub(in crate::interpreter) fn issue(&mut self, user: usize, size: usize) {
        let t = &mut self.totals;
        if user == 0 || size == 0 {
            t.mismatches = t.mismatches.saturating_add(1);
            return;
        }
        if let Some(previous) = self.sizes.get_mut(&user) {
            if *previous != 0 {
                t.mismatches = t.mismatches.saturating_add(1);
                return;
            }
            t.address_reuses = t.address_reuses.saturating_add(1);
            *previous = size;
        } else {
            if self.sizes.len() >= MAX_ADDRESSES || self.sizes.try_reserve(1).is_err() {
                t.dropped = t.dropped.saturating_add(1);
                return;
            }
            self.sizes.insert(user, size);
        }
        t.issued_bytes = t.issued_bytes.saturating_add(size as u64);
        t.issued_count = t.issued_count.saturating_add(1);
        t.live_bytes = t.live_bytes.saturating_add(size as u64);
        t.live_count += 1;
        t.peak_bytes = t.peak_bytes.max(t.live_bytes);
        t.peak_count = t.peak_count.max(t.live_count);
    }

    pub(in crate::interpreter) fn attempt(&mut self, user: i64) {
        let t = &mut self.totals;
        t.release_attempts = t.release_attempts.saturating_add(1);
        if user == 0 {
            t.null_releases = t.null_releases.saturating_add(1);
        } else {
            match self.sizes.get(&(user as usize)) {
                Some(0) => t.double_releases = t.double_releases.saturating_add(1),
                Some(_) => {}
                None if t.dropped != 0 => t.dropped = t.dropped.saturating_add(1),
                None => t.unknown_releases = t.unknown_releases.saturating_add(1),
            }
        }
    }

    pub(in crate::interpreter) fn retire(&mut self, user: usize) {
        let t = &mut self.totals;
        let Some(size) = self.sizes.get_mut(&user).filter(|n| **n != 0) else {
            t.mismatches = t.mismatches.saturating_add(1);
            return;
        };
        let bytes = std::mem::take(size) as u64;
        t.retired_bytes = t.retired_bytes.saturating_add(bytes);
        t.retired_count = t.retired_count.saturating_add(1);
        t.live_bytes -= bytes;
        t.live_count -= 1;
    }
}

impl InterpreterState {
    /// Compare physical traffic with the independent payload and header
    /// indexes. The latter also holds headerless blocks, so only membership
    /// of actual bridge headers is required.
    pub fn cbgr_user_census(&self) -> CbgrUserCensus {
        let ledger = &self.cbgr_user_traffic;
        let mut t = ledger.totals;
        t.indexed_count = self.cbgr_bridge_extents.len() as u64;
        for (&user, &size) in self.cbgr_bridge_extents.entries() {
            t.indexed_bytes = t.indexed_bytes.saturating_add(size as u64);
            if size == 0
                || ledger.sizes.get(&user) != Some(&size)
                || !user
                    .checked_sub(ALLOCATION_HEADER_SIZE as usize)
                    .is_some_and(|header| self.cbgr_allocations.contains(&header))
            {
                t.mismatches = t.mismatches.saturating_add(1);
            }
        }
        if t.indexed_bytes != t.live_bytes
            || t.indexed_count != t.live_count
            || t.issued_bytes == u64::MAX
            || t.release_attempts == u64::MAX
            || t.issued_bytes.checked_sub(t.retired_bytes) != Some(t.live_bytes)
            || t.issued_count.checked_sub(t.retired_count) != Some(t.live_count)
            || t.release_attempts.checked_sub(t.retired_count)
                != t.null_releases
                    .checked_add(t.unknown_releases)
                    .and_then(|n| n.checked_add(t.double_releases))
        {
            t.mismatches = t.mismatches.saturating_add(1);
        }
        t.complete = t.dropped == 0 && t.mismatches == 0;
        t
    }
}
