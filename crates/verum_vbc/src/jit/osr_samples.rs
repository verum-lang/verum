//! Completed live OSR transitions in one JIT cache. These are exact counters,
//! independent of the dispatch sampler's period and randomized selection.
use super::{FunctionId, JitCache, LiveFrameExits};
use verum_common::{List, Maybe, OrderedMap};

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

/// One compile decision for the current image. A pending OSR check may
/// still succeed after a rejected body. Cache hits and live guards do not
/// count as attempts. A missing PC means the decision had no address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmissionSample {
    pub function_id: FunctionId,
    /// Some(0) is the root, Some(n) a nested callee and None an OSR scan.
    pub depth: Maybe<usize>,
    pub metered: bool,
    pub outcome: &'static str,
    /// For scan_* details, the candidate header if one was identified.
    pub header_pc: Maybe<u32>,
    /// Original guest opcode associated with this decision, if available.
    pub pc: Maybe<u32>,
    pub attempts: u64,
}

type AdmissionKey = (u32, Maybe<usize>, bool, &'static str, Maybe<u32>, Maybe<u32>);
type Failure = (Maybe<u32>, &'static str, Maybe<u32>);

// A resolver can compile another slot. Accumulate the bounded details
// locally, then merge them into the image after the resolver returns.
#[derive(Default)]
pub(super) struct LoopScan {
    rows: List<Failure>,
    lost: u64,
    pending: Maybe<Failure>,
}

impl LoopScan {
    pub(super) fn note(&mut self, header: Maybe<u32>, why: &'static str, pc: Maybe<u32>) {
        if self.rows.len() < 64 {
            self.rows.push((header, why, pc));
        } else {
            self.lost = self.lost.saturating_add(1);
        }
    }

    // Early continuations reject the current interval at its last stage.
    // A successful interval clears pending before beginning the next one.
    pub(super) fn begin(&mut self, header: u32) {
        self.pending = Some((Some(header), "scan_control_flow", None));
    }

    pub(super) fn stage(&mut self, why: &'static str, pc: Maybe<u32>) {
        if let Some(row) = &mut self.pending {
            row.1 = why;
            row.2 = pc;
        }
    }

    pub(super) fn finish(&mut self, accepted: bool) {
        if let Some((header, why, pc)) = self.pending.take()
            && !accepted
        {
            self.note(header, why, pc);
        }
    }
}

/// Retain the first 4096 distinct sites. Later sites contribute to the
/// unattributed counts without evicting or merging any retained site.
#[derive(Default)]
pub struct OsrSamples {
    sites: OrderedMap<(u32, u32, u32), OsrExits>,
    unattributed: OsrExits,
    admissions: OrderedMap<AdmissionKey, u64>,
    admission_losses: u64,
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

impl OsrSamples {
    pub(super) fn record_admission(
        &mut self,
        id: FunctionId,
        depth: Maybe<usize>,
        metered: bool,
        outcome: &'static str,
        pc: Maybe<u32>,
    ) {
        self.add_admission((id.0, depth, metered, outcome, None, pc));
    }

    pub(super) fn record_scan(&mut self, id: FunctionId, metered: bool, scan: LoopScan) {
        self.admission_losses = self.admission_losses.saturating_add(scan.lost);
        for (header, why, pc) in scan.rows {
            self.add_admission((id.0, None, metered, why, header, pc));
        }
    }

    fn add_admission(&mut self, key: AdmissionKey) {
        let count = if self.admissions.len() < MAX_ROWS {
            self.admissions.entry(key).or_default()
        } else {
            self.admissions
                .get_mut(&key)
                .unwrap_or(&mut self.admission_losses)
        };
        *count = count.saturating_add(1);
    }

    pub(super) fn reject_body(
        &mut self,
        id: FunctionId,
        depth: usize,
        metered: bool,
        reason: &super::JitRejectReason,
    ) {
        use super::JitRejectReason as R;
        let (code, pc) = match reason {
            R::MissingTypedFacts(_) => ("missing_facts", None),
            R::InvalidTypedFacts(_) => ("invalid_facts", None),
            R::NotPureNoAlloc(_) => ("not_pure_no_alloc", None),
            R::UnsupportedValueRep { .. } => ("unsupported_value", None),
            R::RegisterWindowTooLarge { .. } => ("register_window", None),
            R::EmptyOrMissingBody(_) => ("missing_body", None),
            R::RegionTooLarge { .. } => ("region_limit", None),
            R::DecodeFailed { pc, .. } => ("decode_failed", Some(*pc)),
            R::UnsupportedInstruction { pc, .. } => ("unsupported_instruction", Some(*pc)),
            R::RegisterOutOfBounds { pc, .. } => ("register_bounds", Some(*pc)),
            R::InvalidBranchTarget { pc, .. } => ("branch_target", Some(*pc)),
            R::CalleeDepthExceeded { pc, .. } => ("depth_deferred", Some(*pc)),
        };
        self.record_admission(id, Some(depth), metered, code, pc);
    }

    pub fn admissions(&self) -> impl Iterator<Item = AdmissionSample> + '_ {
        self.admissions
            .iter()
            .map(
                |(&(id, depth, metered, outcome, header_pc, pc), &attempts)| AdmissionSample {
                    function_id: FunctionId(id),
                    depth,
                    metered,
                    outcome,
                    header_pc,
                    pc,
                    attempts,
                },
            )
    }

    pub fn admission_losses(&self) -> u64 {
        self.admission_losses
    }
}

/// Disjoint logical contributions to [`JitCache::whole_function_exits`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FunctionExitBreakdown {
    /// Direct calls and ordinary frames, including root invocations.
    pub ordinary: LiveFrameExits,
    /// Single readers outside a paired entry, including group continuations.
    pub readers: u64,
    /// First and second results committed by paired entries, respectively.
    pub pair_first: u64,
    pub pair_second: u64,
}

impl JitCache {
    pub fn osr_samples(&self) -> &OsrSamples {
        &self.osr_samples
    }

    /// Exclude OSR and multi-reader groups. Each published unary reader,
    /// including either half of a native pair, counts as a whole function.
    /// A saturated or inconsistent total does not support exact attribution.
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

    /// Partition the same totals by publication path. A native entry that
    /// exits without publishing its result adds no reader to this ledger.
    pub fn function_exit_breakdown(&self) -> Maybe<FunctionExitBreakdown> {
        let mut ordinary = self.whole_function_exits()?;
        let p = self.reader_publications;
        if p.pair_second > p.pair_first {
            return None;
        }
        let unary = p.windows.checked_sub(self.borrowed_sequence_exits())?;
        ordinary.returned = ordinary.returned.checked_sub(unary)?;
        Some(FunctionExitBreakdown {
            ordinary,
            readers: unary.checked_sub(p.pair_first)?.checked_sub(p.pair_second)?,
            pair_first: p.pair_first,
            pair_second: p.pair_second,
        })
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_osr_samples.rs"]
mod tests;
