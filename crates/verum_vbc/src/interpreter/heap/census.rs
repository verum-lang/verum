//! Optional, per-heap provenance of published objects. A missed sample
//! never changes VM allocation, ownership, or the outcome of a dispatch.
//! The table is indexed by addresses, but no pointer escapes the report.
use super::{Heap, OBJECT_HEADER_SIZE, Object, TypeId};
use crate::{FunctionId, interpreter::CallStack};
use indexmap::IndexMap;
use serde::Serialize;
use std::panic::Location;
use verum_common::{List, Maybe};

const MAX_LIVE: usize = 262_144;
const MAX_SITES: usize = 65_536;

/// Entry to a dispatch, before reading the opcode. PCs are function-relative.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct HeapOrigin {
    /// Function whose dispatch issued or transferred the object.
    pub function_id: FunctionId,
    /// Byte offset of the opcode at entry to the dispatch.
    pub pc: u32,
    /// Immediately enclosing VM function, absent for the entry frame.
    pub caller: Maybe<FunctionId>,
    /// Byte offset at which the enclosing function resumes.
    pub return_pc: Maybe<u32>,
}

impl HeapOrigin {
    fn key(self) -> (u32, u32, Maybe<u32>, Maybe<u32>) {
        (
            self.function_id.0,
            self.pc,
            self.caller.map(|f| f.0),
            self.return_pc,
        )
    }
}

/// Objects with identical allocation and last transfer sites and size.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HeapCensusRow {
    /// Live header type after any ownership transfer.
    pub type_id: TypeId,
    /// Total header and payload bytes for the group.
    pub bytes: usize,
    /// Header and payload bytes per member of this group.
    pub object_bytes: usize,
    /// Number of live allocations represented by the group.
    pub objects: usize,
    /// Allocation source relative to the VBC source root, or a host basename.
    pub file: &'static str,
    /// One-based line of the allocation site in the source file.
    pub line: u32,
    /// Original dispatch site, absent for allocations outside dispatch.
    pub origin: Maybe<HeapOrigin>,
    /// Most recent dispatch to issue a new generation in place.
    pub reissued: Maybe<HeapOrigin>,
}

/// Cumulative physical allocations at one producer since the last clear.
/// Retirements stay attributed to the original producer across transfers.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HeapTrafficRow {
    /// Header type at publication, before any in-place change of owner.
    pub type_id: TypeId,
    /// Allocation source relative to VBC, or a host basename.
    pub file: &'static str,
    /// One-based line of the allocation site.
    pub line: u32,
    /// Dispatch at publication, absent outside the interpreter.
    pub origin: Maybe<HeapOrigin>,
    /// Number of published objects, including ones already freed.
    pub objects: u64,
    /// Header and payload bytes issued across all object sizes.
    pub bytes: u64,
    /// Objects whose lifetime has ended.
    pub retired_objects: u64,
    /// Corresponding bytes returned to the allocator.
    pub retired_bytes: u64,
}

#[derive(Default)]
struct Totals {
    objects: u64,
    bytes: u64,
    retired: u64,
}

impl Totals {
    fn physical(stats: &super::HeapStats) -> Self {
        Self {
            objects: stats.total_allocs - stats.elided_allocs,
            bytes: stats.total_bytes - stats.elided_bytes,
            retired: stats.total_frees - stats.elided_allocs,
        }
    }
}

/// Physical heap at the observation point. Byte totals include headers,
/// exclude page slack and ignore purely logical allocation charges.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HeapCensus {
    /// True when sampling had no losses and both totals reconcile.
    pub complete: bool,
    /// Header and payload bytes reported by the allocator.
    pub live_bytes: usize,
    /// Occupied slots and standalone objects reported by the allocator.
    pub live_objects: usize,
    /// Bytes attributed to objects with a validated live identity.
    pub tracked_bytes: usize,
    /// Number of objects with a validated live identity.
    pub tracked_objects: usize,
    /// Missed samples since the last heap clear, including capacity misses.
    pub dropped: u64,
    /// Lifetime inconsistencies or invalid samples. Never count a stale row.
    pub mismatches: u64,
    /// In-place generation changes since clear, including retired objects.
    pub reissues: u64,
    /// Live allocation groups in decreasing byte order with stable tie breaks.
    pub rows: List<HeapCensusRow>,
    /// Publication and retirement volume sorted by descending published bytes.
    pub traffic: List<HeapTrafficRow>,
}

struct Issue {
    // Stable until clear: only the live address table removes entries.
    site: usize,
    generation: u32,
    epoch: u16,
    bytes: usize,
    location: &'static Location<'static>,
    origin: Maybe<HeapOrigin>,
    reissued: Maybe<HeapOrigin>,
}

impl Issue {
    fn matches(&self, object: &Object) -> bool {
        self.generation == object.generation()
            && self.epoch == object.epoch()
            && self.bytes == OBJECT_HEADER_SIZE + object.size() as usize
    }
}

#[derive(Hash, PartialEq, Eq)]
struct Producer {
    origin: Maybe<HeapOrigin>,
    type_id: TypeId,
    file: &'static str,
    line: u32,
}

pub(super) struct Ledger {
    sites: IndexMap<Producer, HeapTrafficRow>,
    baseline: Totals,
    limit: usize,
    live: IndexMap<usize, Issue>,
    dropped: u64,
    mismatches: u64,
    reissues: u64,
}

impl Default for Ledger {
    fn default() -> Self {
        Self {
            sites: IndexMap::new(),
            baseline: Totals::default(),
            limit: MAX_LIVE,
            live: IndexMap::new(),
            dropped: 0,
            mismatches: 0,
            reissues: 0,
        }
    }
}

impl Ledger {
    pub(super) fn clear(&mut self, stats: &super::HeapStats) {
        *self = Self {
            limit: self.limit,
            // Allocator counters outlive the heap contents.
            baseline: Totals::physical(stats),
            ..Self::default()
        };
    }

    pub(super) fn issue(
        &mut self,
        object: &Object,
        origin: Maybe<HeapOrigin>,
        location: &'static Location<'static>,
    ) {
        if self.live.len() >= self.limit || self.live.try_reserve(1).is_err() {
            self.dropped = self.dropped.saturating_add(1);
            return;
        }
        let key = Producer {
            origin,
            type_id: object.type_id(),
            file: location.file(),
            line: location.line(),
        };
        let bytes = OBJECT_HEADER_SIZE + object.size() as usize;
        let site = if let Some((index, _, row)) = self.sites.get_full_mut(&key) {
            row.objects += 1;
            row.bytes += bytes as u64;
            index
        } else {
            if self.sites.len() >= MAX_SITES.min(self.limit) || self.sites.try_reserve(1).is_err() {
                self.dropped = self.dropped.saturating_add(1);
                return;
            }
            let row = HeapTrafficRow {
                type_id: key.type_id,
                file: source_file(key.file),
                line: key.line,
                origin,
                objects: 1,
                bytes: bytes as u64,
                retired_objects: 0,
                retired_bytes: 0,
            };
            self.sites.insert_full(key, row).0
        };
        let issue = Issue {
            site,
            generation: object.generation(),
            epoch: object.epoch(),
            bytes,
            location,
            origin,
            reissued: None,
        };
        if self.live.insert(object.as_ptr().addr(), issue).is_some() {
            self.mismatches = self.mismatches.saturating_add(1);
        }
    }

    pub(super) fn retire(&mut self, object: &Object) {
        let Some(issue) = self.live.swap_remove(&object.as_ptr().addr()) else {
            if self.dropped == 0 {
                self.mismatches = self.mismatches.saturating_add(1);
            }
            return;
        };
        if !issue.matches(object) {
            self.mismatches = self.mismatches.saturating_add(1);
            return;
        }
        let (_, row) = self
            .sites
            .get_index_mut(issue.site)
            .expect("append-only producer table");
        row.retired_objects += 1;
        row.retired_bytes += issue.bytes as u64;
    }
}

// Strip host directories at the boundary, including paths from remapped builds.
fn source_file(file: &'static str) -> &'static str {
    for marker in ["crates/verum_vbc/src/", "crates\\verum_vbc\\src\\"] {
        if let Some((_, relative)) = file.rsplit_once(marker) {
            return relative;
        }
    }
    file.rsplit(['/', '\\']).next().unwrap_or("")
}

impl Heap {
    /// Lower the census budget for this heap while empty. Clearing preserves
    /// the configured limit. A full ledger retains existing live samples.
    pub fn set_census_limit(&mut self, limit: usize) -> bool {
        if self.object_count() != 0 || limit > MAX_LIVE {
            return false;
        }
        self.census.limit = limit;
        true
    }

    pub(in crate::interpreter) fn census_dispatch(&mut self, stack: &CallStack) {
        self.census_origin = stack.current().map(|frame| {
            let caller = stack.parent().map(|parent| parent.function);
            HeapOrigin {
                function_id: frame.function,
                pc: frame.pc,
                caller,
                return_pc: caller.map(|_| frame.return_pc),
            }
        });
    }

    /// The validated ownership transfer keeps both allocations in place,
    /// issuing fresh generations within the same heap epoch.
    pub(in crate::interpreter) fn census_reissue(&mut self, object: &Object) {
        let ledger = &mut self.census;
        ledger.reissues = ledger.reissues.saturating_add(1);
        let Some(issue) = ledger.live.get_mut(&object.as_ptr().addr()) else {
            if ledger.dropped == 0 {
                ledger.mismatches = ledger.mismatches.saturating_add(1);
            }
            return;
        };
        if issue.epoch != object.epoch()
            || issue.generation == object.generation()
            || issue.bytes != OBJECT_HEADER_SIZE + object.size() as usize
        {
            ledger.mismatches = ledger.mismatches.saturating_add(1);
            return;
        }
        issue.generation = object.generation();
        issue.reissued = self.census_origin;
    }

    /// Cross-check each tracked identity against allocator membership and
    /// independently reconcile the total count and bytes with the live heap.
    pub fn census(&self) -> HeapCensus {
        let ledger = &self.census;
        let mut report = HeapCensus {
            complete: false,
            live_bytes: self.allocated(),
            live_objects: self.object_count(),
            tracked_bytes: 0,
            tracked_objects: 0,
            dropped: ledger.dropped,
            mismatches: ledger.mismatches,
            reissues: ledger.reissues,
            rows: List::new(),
            traffic: List::new(),
        };
        if report.rows.try_reserve_exact(ledger.live.len()).is_err() {
            report.dropped = report.dropped.saturating_add(ledger.live.len() as u64);
            return report;
        }
        for (&address, issue) in &ledger.live {
            let object = self
                .objects
                .get(std::ptr::without_provenance(address))
                .map(|ptr| Object { ptr })
                .filter(|o| issue.matches(o));
            let Some(object) = object else {
                report.mismatches = report.mismatches.saturating_add(1);
                continue;
            };
            report.tracked_bytes = report.tracked_bytes.saturating_add(issue.bytes);
            report.tracked_objects += 1;
            report.rows.push(HeapCensusRow {
                type_id: object.type_id(),
                object_bytes: issue.bytes,
                bytes: issue.bytes,
                objects: 1,
                file: source_file(issue.location.file()),
                line: issue.location.line(),
                origin: issue.origin,
                reissued: issue.reissued,
            });
        }
        if report
            .traffic
            .try_reserve_exact(ledger.sites.len())
            .is_err()
        {
            report.dropped = report.dropped.saturating_add(ledger.sites.len() as u64);
            return report;
        }
        let mut total = Totals::default();
        let mut retired_bytes = 0;
        for row in ledger.sites.values() {
            total.objects += row.objects;
            total.bytes += row.bytes;
            total.retired += row.retired_objects;
            retired_bytes += row.retired_bytes;
            report.traffic.push(row.clone());
        }
        report.traffic.as_mut_slice().sort_unstable_by_key(|r| {
            (
                std::cmp::Reverse(r.bytes),
                r.origin.map(HeapOrigin::key),
                r.type_id.0,
                r.file,
                r.line,
            )
        });
        let stats = Totals::physical(&self.stats);
        let base = &ledger.baseline;
        report.complete = report.dropped == 0
            && stats.objects.checked_sub(base.objects) == Some(total.objects)
            && stats.bytes.checked_sub(base.bytes) == Some(total.bytes)
            && stats.retired.checked_sub(base.retired) == Some(total.retired)
            && total.objects.checked_sub(total.retired) == Some(report.live_objects as u64)
            && total.bytes.checked_sub(retired_bytes) == Some(report.live_bytes as u64)
            && report.mismatches == 0
            && report.tracked_bytes == report.live_bytes
            && report.tracked_objects == report.live_objects;
        // Use the already bounded report buffer for aggregation and ordering.
        let key = |r: &HeapCensusRow| {
            (
                r.origin.map(HeapOrigin::key),
                r.reissued.map(HeapOrigin::key),
                r.type_id.0,
                r.object_bytes,
                r.file,
                r.line,
            )
        };
        report.rows.as_mut_slice().sort_unstable_by_key(key);
        report.rows.dedup_by(|next, previous| {
            if key(next) != key(previous) {
                return false;
            }
            previous.bytes = previous.bytes.saturating_add(next.bytes);
            previous.objects += next.objects;
            true
        });
        report
            .rows
            .as_mut_slice()
            .sort_unstable_by_key(|r| (std::cmp::Reverse(r.bytes), key(r)));
        report
    }
}
