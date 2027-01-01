//! Completed live OSR transitions in one JIT cache. These are exact counters,
//! independent of the dispatch sampler's period and randomized selection.
use super::{FunctionId, JitCache, LiveFrameExits};
use verum_common::{Maybe, OrderedMap};

const MAX_ROWS: usize = 4096;

pub(super) enum Exit {
    Clean,
    Deoptimized,
    EntryGuard,
}

/// Disjoint counts. A materialized transition resumes Tier 0 at the exit PC.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OsrExits {
    /// Materialized at a verified out-of-loop successor.
    pub clean: u64,
    /// Materialized elsewhere, including fuel exhaustion and fault replay.
    pub deoptimized: u64,
    /// The metered native entry declined without retiring a step or restoring slots.
    pub entry_guards: u64,
}

/// PCs are byte offsets relative to this function in the cache's image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OsrSample {
    pub function_id: FunctionId,
    pub entry_pc: u32,
    pub exit_pc: u32,
    pub exits: OsrExits,
}

/// Retain the first 4096 distinct sites. Later sites contribute to the
/// unattributed counts without evicting or merging any retained site.
#[derive(Default)]
pub struct OsrSamples {
    sites: OrderedMap<(u32, u32, u32), OsrExits>,
    unattributed: OsrExits,
}

impl OsrSamples {
    pub(super) fn record(&mut self, id: FunctionId, entry_pc: u32, exit_pc: u32, exit: Exit) {
        let key = (id.0, entry_pc, exit_pc);
        let counts = if self.sites.len() < MAX_ROWS {
            self.sites.entry(key).or_default()
        } else {
            self.sites.get_mut(&key).unwrap_or(&mut self.unattributed)
        };
        let counter = match exit {
            Exit::Clean => &mut counts.clean,
            Exit::Deoptimized => &mut counts.deoptimized,
            Exit::EntryGuard => &mut counts.entry_guards,
        };
        *counter = counter.saturating_add(1);
    }

    /// Ordered by function, entry and actual resume PC.
    pub fn rows(&self) -> impl Iterator<Item = OsrSample> + '_ {
        self.sites
            .iter()
            .map(|(&(id, entry_pc, exit_pc), &exits)| OsrSample {
                function_id: FunctionId(id),
                entry_pc,
                exit_pc,
                exits,
            })
    }

    pub fn unattributed(&self) -> OsrExits {
        self.unattributed
    }

    /// Includes the unattributed remainder. As with LiveFrameExits, each
    /// counter saturates independently.
    pub fn totals(&self) -> OsrExits {
        self.rows().fold(self.unattributed, |mut sum, row| {
            sum.clean = sum.clean.saturating_add(row.exits.clean);
            sum.deoptimized = sum.deoptimized.saturating_add(row.exits.deoptimized);
            sum.entry_guards = sum.entry_guards.saturating_add(row.exits.entry_guards);
            sum
        })
    }
}

impl JitCache {
    pub fn osr_samples(&self) -> &OsrSamples {
        &self.osr_samples
    }

    /// Exclude OSR and shared-reader groups from the combined totals. A saturated or inconsistent
    /// total does not support exact attribution.
    pub fn whole_function_exits(&self) -> Maybe<LiveFrameExits> {
        let total = self.live_frame_exits();
        if total.returned == u64::MAX || total.deoptimized == u64::MAX {
            return None;
        }
        let osr = self.osr_samples.totals();
        Some(LiveFrameExits {
            returned: total.returned.checked_sub(osr.clean)?.checked_sub(self.borrowed_sequence_exits())?,
            deoptimized: total
                .deoptimized
                .checked_sub(osr.deoptimized)?
                .checked_sub(osr.entry_guards)?,
        })
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_osr_samples.rs"]
mod tests;
