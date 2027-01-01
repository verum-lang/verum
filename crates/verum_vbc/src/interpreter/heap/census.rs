//! Optional, per-heap provenance of published objects. A missed sample
//! never changes VM allocation, ownership, or the outcome of a dispatch.
//! Page slots own compact issue records. No pointer escapes the report.
use super::{Heap, OBJECT_HEADER_SIZE, Object, TypeId, pages::Objects};
use crate::iteration_step::ownership::{self, FreshStep};
use crate::{FunctionId, interpreter::CallStack};
use indexmap::{IndexMap, IndexSet};
use serde::Serialize;
use std::num::{NonZeroU16, NonZeroU32};
use std::panic::Location;
use verum_common::{List, Maybe};

// At most 48 MiB of occupied issue records; page slack has a separate
// bound in Objects. Distinct producer, transfer and report keys have their
// own bounds and are never reserved in proportion to the live population.
pub(super) const MAX_LIVE: usize = 3 * 1024 * 1024;
const MAX_GROUPS: usize = 262_144;
const MAX_SITES: usize = 65_536;
const MAX_VARIANTS: usize = 4096;
const MAX_ITERATION_RUNS: usize = 4096;
// Preserve the difference between a dispatch-free transfer and an unknown site.
const LOST_TRANSFER: NonZeroU16 = NonZeroU16::MAX;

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

/// Last guard that prevented a private return. When several static
/// constraints apply, this records the first classification in the planner.
/// The method offsets and branch are obligations, not executed instructions.
#[derive(Debug, Clone, Copy, Default, Hash, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum VariantRefusal {
    /// Never report a publication without an identified guard.
    #[default]
    Unclassified,
    /// More than one payload field.
    Arity,
    /// A receiver could still refer to the caller's destination.
    BorrowedReceiver,
    /// The proof needs an observation after the projection.
    ConsumerDeferred,
    /// The consumer needs more than the supported single projection.
    ConsumerMultipleProjections,
    /// One method remains outside the supported numeric prefix.
    ConsumerOneMethod,
    /// A branch can bypass a required method.
    ConsumerSkipEdge,
    /// Two method dispatches remain to be checked.
    ConsumerTwoMethods,
    /// A call argument lacks a live read-only proof.
    DirectOperands,
    /// The expected logical instruction count would overflow.
    DueOverflow,
    /// The producer and caller windows are incompatible.
    FrameShape,
    /// The return would exceed the remaining instruction budget.
    Fuel,
    /// An exception handler may observe the value.
    Handler,
    /// The allocator could not commit a private return.
    HeapGuard,
    /// The current interpreter mode disallows transient returns.
    Ineligible,
    /// Missing the producer or its caller.
    MissingFrame,
    /// The candidate lost its cached plan.
    MissingPlan,
    /// The numeric prefix did not meet its runtime conditions.
    NumericGuard,
    /// A trace, task, diagnostic or resource guard requires normal dispatch.
    ObservabilityOrLimits,
    /// The field is not an eligible scalar.
    PayloadKind,
    /// The source is outside the producer's register window.
    PayloadRegister,
    /// Another lifetime ticket is pending.
    Pending,
    /// The bounded proof cache has no free slot.
    PlanCapacity,
    /// Execution would cross a mandatory polling boundary.
    Poll,
    /// The producer cannot return in a single uninterrupted dispatch.
    ProducerWindow,
    /// The source value and its destination do not meet projection requirements.
    Projection,
    /// The consumer analysis failed to prove the use pattern.
    UnsupportedConsumer,
    /// The proof ended before consumer analysis.
    UnsupportedProducer,
    /// A frame is outside the verified function set.
    Unverified,
    /// The frames failed validation at the private return boundary.
    WindowFrame,
}

/// Decision at the last real MakeVariantTyped publication. Dispatch PC
/// may differ from the producer PC when the iterator prefix was folded.
#[derive(Debug, Clone, Copy, Default, Hash, Eq, PartialEq, Serialize)]
pub struct VariantDecision {
    /// First recorded obstacle on the attempted path.
    pub reason: VariantRefusal,
    /// Sorted caller PCs after method calls. Zero marks an unused slot.
    pub methods: [u16; 2],
    /// PC after the conditional branch and the destination that skips a method.
    pub skip: Maybe<(u16, u16)>,
    /// Whether the proof requires a deferred check.
    pub deferred: bool,
    /// Whether the window includes a numeric prefix.
    pub numeric: bool,
    /// Caller PC after the final use, or zero if no plan was obtained.
    pub after_use: u32,
}

/// Group identical successful publications, separating caller and return PC.
#[derive(Debug, Clone, Copy, Hash, Eq, PartialEq, Serialize)]
pub struct VariantDecline {
    /// Dispatch coordinates, including the caller and return PC if available.
    pub origin: Maybe<HeapOrigin>,
    /// Byte offset after the typed variant constructor in the producer.
    pub after_make: u32,
    /// Validated variant type.
    pub type_id: TypeId,
    /// Discriminant of the constructed value.
    pub tag: u32,
    /// Number of payload fields.
    pub arity: u32,
    /// Recorded guard or static proof constraint for this publication.
    pub decision: VariantDecision,
    /// Static producer and projection evidence for a single image. This
    /// does not establish actual receiver binding, aliases or lifetime.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) fresh_step: Maybe<FreshStep>,
}

/// One nonempty batch in a single verified image. The last private return
/// can leave a prefix in the caller without completing another backedge.
/// Consecutive complete turns provide opportunities for forwarding. Only a
/// committed replacement of the previous recovery image counts as a carry.
#[derive(Debug, Clone, Copy, Hash, Eq, PartialEq, Serialize)]
pub struct IterationRun {
    /// Enclosing function in the verified image.
    pub caller: FunctionId,
    /// Function-relative byte PC of the binding at the loop header.
    pub header: u32,
    /// Selected method in the same image.
    pub target: FunctionId,
    /// Function-relative byte PC where the caller resumes after the method.
    pub return_pc: u32,
    /// A warm entry has already charged the first binding.
    pub bind_paid: bool,
    /// Reservation after the fuel and poll constraints.
    pub requested_turns: u16,
    /// Private projections committed, including any short last turn.
    pub projected_turns: u16,
    /// Consecutive returns to the header at the expected logical cost.
    pub full_turns: u16,
    /// Committed indexed turns that replaced an unpublished recovery image.
    pub carried_turns: u16,
    /// Previous-turn lanes copied into those committed turns.
    pub forwarded_lanes: u32,
    /// Final register writes avoided by replacing the previous image.
    pub saved_writes: u32,
    /// Caller PC after the last projection, before any materialization.
    pub exit_pc: u32,
    /// Expected cost of one complete turn including its binding.
    pub scheduled_steps: u64,
    /// Actual cost of the projected turns excluding any prepaid binding.
    pub charged_steps: u64,
}

/// Reasons for stopping after at least one complete turn and before the
/// requested count. A taken branch does not by itself prove a None return.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct IterationEarlyExits {
    /// The next projection's logical instruction count would overflow.
    pub due_overflow: u64,
    /// The producer chose its alternate branch before updating the cursor.
    pub producer_branch: u64,
    /// Subset of producer_branch committed through the empty-result consumer.
    pub terminal_committed: u64,
    /// A comparison, checked arithmetic or inline payload guard declined.
    pub scalar_guard: u64,
    /// The pre-store poll did not permit publishing the cursor update.
    pub store_poll: u64,
    /// The update lost its checked storage or write permission.
    pub store_guard: u64,
    /// The cursor advanced but the private return could not be committed.
    pub projection_miss: u64,
}

/// Scheduling diagnostics only. The PCs identify actual dispatch sites,
/// never authorization to enter an optimized region.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct IterationProbe {
    /// Current caller in this image.
    pub caller: FunctionId,
    /// Function-relative site (Bind, backedge, indexed header, store block or Call).
    /// Terminal reasons ending in "_resume" identify the caller's return PC,
    /// not the opcode. A top-level terminal has caller == target and PC zero.
    pub header: u32,
    /// Selected producer or callee. Local operations use the caller.
    pub target: FunctionId,
    /// Event within its gate. Gates along the same path overlap. Closed
    /// scopes count owners, completed backedges and instruction charges
    /// independently, without adding them to the ordinary batch ledger.
    pub reason: &'static str,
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
    /// Uninterrupted iterator batches with at least one completed private return.
    pub iteration_batches: u64,
    /// Cumulative disjoint counts for 0 < full == projected < requested.
    pub iteration_early_exits: IterationEarlyExits,
    /// Individual method frames omitted by those batches since clear.
    pub elided_method_frames: u64,
    /// Private prefixes resumed in a physical frame after the cursor write.
    pub materialized_method_frames: u64,
    /// Cumulative lengths and exits by bound call site, one sample per batch.
    pub iteration_runs: List<(IterationRun, u64)>,
    /// Version 1 reports the Flow subset of committed closed scopes, even
    /// when no scope committed. Older snapshots lack this field.
    pub closed_flow_version: u8,
    /// Cumulative scheduling events. A lookup, admission, and exit may
    /// belong to the same invocation. No elapsed time is attributed.
    pub iteration_probes: List<(IterationProbe, u64)>,
    /// Lost batch samples disqualify site attribution.
    pub iteration_losses: u64,
    /// Live allocation groups in decreasing byte order with stable tie breaks.
    pub rows: List<HeapCensusRow>,
    /// Publication and retirement volume sorted by descending published bytes.
    pub traffic: List<HeapTrafficRow>,
    /// Only physical publications, cumulative since clear.
    pub variant_declines: List<(VariantDecline, u64)>,
    /// Unrecorded publications disqualify reason attribution.
    pub variant_losses: u64,
}

// Producer IDs are one-based so an empty slot costs no extra discriminant.
// Only the mutable identity and two stable IDs are repeated per live object.
#[derive(Clone, Copy)]
pub(super) struct Issue {
    site: NonZeroU32,
    generation: u32,
    size: u32,
    epoch: u16,
    transfer: Maybe<NonZeroU16>,
}

const _: () = assert!(std::mem::size_of::<Maybe<Issue>>() == 16);

impl Issue {
    fn matches(&self, object: &Object) -> bool {
        self.generation == object.generation()
            && self.epoch == object.epoch()
            && self.size == object.size()
    }

    fn site_index(self) -> usize {
        self.site.get() as usize - 1
    }
}

#[derive(Hash, PartialEq, Eq)]
struct Group {
    site: NonZeroU32,
    transfer: Maybe<NonZeroU16>,
    type_id: TypeId,
    size: u32,
}

#[derive(Hash, PartialEq, Eq)]
struct Producer {
    origin: Maybe<HeapOrigin>,
    type_id: TypeId,
    file: &'static str,
    line: u32,
}

pub(super) struct Ledger {
    decision: VariantDecision,
    variants: IndexMap<VariantDecline, (u64, Maybe<FreshStep>)>,
    mixed_variant_images: bool,
    variant_losses: u64,
    sites: IndexMap<Producer, HeapTrafficRow>,
    baseline: Totals,
    limit: usize,
    transfers: IndexSet<HeapOrigin>,
    live: usize,
    dropped: u64,
    mismatches: u64,
    reissues: u64,
    iteration_batches: u64,
    iteration_early_exits: IterationEarlyExits,
    elided_method_frames: u64,
    materialized_method_frames: u64,
    iteration_probes: IndexMap<IterationProbe, u64>,
    iteration_runs: IndexMap<IterationRun, u64>,
    iteration_losses: u64,
}

impl Default for Ledger {
    fn default() -> Self {
        Self {
            sites: IndexMap::new(),
            decision: VariantDecision::default(),
            variants: IndexMap::new(),
            mixed_variant_images: false,
            variant_losses: 0,
            baseline: Totals::default(),
            limit: MAX_LIVE,
            transfers: IndexSet::new(),
            live: 0,
            dropped: 0,
            mismatches: 0,
            reissues: 0,
            iteration_batches: 0,
            iteration_early_exits: IterationEarlyExits::default(),
            elided_method_frames: 0,
            materialized_method_frames: 0,
            iteration_probes: IndexMap::new(),
            iteration_runs: IndexMap::new(),
            iteration_losses: 0,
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
        objects: &mut Objects,
        object: &Object,
        origin: Maybe<HeapOrigin>,
        location: &'static Location<'static>,
    ) {
        if self.live >= self.limit {
            self.dropped = self.dropped.saturating_add(1);
            return;
        }
        let key = Producer {
            origin,
            type_id: object.type_id(),
            file: location.file(),
            line: location.line(),
        };
        let site = self.sites.get_index_of(&key);
        if site.is_none()
            && (self.sites.len() >= MAX_SITES.min(self.limit) || self.sites.try_reserve(1).is_err())
        {
            self.dropped = self.dropped.saturating_add(1);
            return;
        }
        let Some(slot) = objects.census_slot(object.as_ptr(), true) else {
            self.dropped = self.dropped.saturating_add(1);
            return;
        };
        if slot.is_some() {
            self.mismatches = self.mismatches.saturating_add(1);
            return;
        }
        let index = site.unwrap_or_else(|| {
            let row = HeapTrafficRow {
                type_id: key.type_id,
                file: source_file(key.file),
                line: key.line,
                origin,
                objects: 0,
                bytes: 0,
                retired_objects: 0,
                retired_bytes: 0,
            };
            self.sites.insert_full(key, row).0
        });
        let (_, row) = self
            .sites
            .get_index_mut(index)
            .expect("append-only producer table");
        let bytes = OBJECT_HEADER_SIZE as u64 + u64::from(object.size());
        let (Some(count), Some(total)) = (row.objects.checked_add(1), row.bytes.checked_add(bytes))
        else {
            self.dropped = self.dropped.saturating_add(1);
            return;
        };
        row.objects = count;
        row.bytes = total;
        *slot = Some(Issue {
            site: NonZeroU32::new((index + 1) as u32).expect("bounded producer index"),
            generation: object.generation(),
            epoch: object.epoch(),
            size: object.size(),
            transfer: None,
        });
        self.live += 1;
    }

    pub(super) fn retire(&mut self, objects: &mut Objects, object: &Object) {
        let Some(issue) = objects
            .census_slot(object.as_ptr(), false)
            .and_then(Option::take)
        else {
            if self.dropped == 0 {
                self.mismatches = self.mismatches.saturating_add(1);
            }
            return;
        };
        self.live -= 1;
        if !issue.matches(object) {
            self.mismatches = self.mismatches.saturating_add(1);
            return;
        }
        let (_, row) = self
            .sites
            .get_index_mut(issue.site_index())
            .expect("append-only producer table");
        let bytes = OBJECT_HEADER_SIZE as u64 + u64::from(issue.size);
        let (Some(count), Some(total)) = (
            row.retired_objects.checked_add(1),
            row.retired_bytes.checked_add(bytes),
        ) else {
            self.mismatches = self.mismatches.saturating_add(1);
            return;
        };
        row.retired_objects = count;
        row.retired_bytes = total;
    }

    fn transfer(&mut self, origin: HeapOrigin) -> Maybe<NonZeroU16> {
        let index = if let Some(i) = self.transfers.get_index_of(&origin) {
            i
        } else {
            if self.transfers.len() >= self.limit.min(u16::MAX as usize - 1)
                || self.transfers.try_reserve(1).is_err()
            {
                return None;
            }
            self.transfers.insert_full(origin).0
        };
        NonZeroU16::new((index + 1) as u16)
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
    /// IDs and PCs may be reused by a replacement image. Preserve counts
    /// and live allocations, but withhold static evidence until heap reset.
    pub(in crate::interpreter) fn census_image_replaced(&mut self) {
        let ledger = &mut self.census;
        if ledger.mixed_variant_images || ledger.variants.is_empty() {
            return;
        }
        ledger.mixed_variant_images = true;
        for (_, evidence) in ledger.variants.values_mut() {
            *evidence = None;
        }
    }

    pub(in crate::interpreter) fn variant_begin(&mut self) {
        self.census.decision = VariantDecision::default();
    }

    pub(in crate::interpreter) fn variant_guard(&mut self, reason: VariantRefusal) {
        self.census.decision.reason = reason;
    }

    pub(in crate::interpreter) fn variant_plan(
        &mut self,
        methods: [u16; 2],
        skip: Maybe<(u16, u16)>,
        deferred: bool,
        numeric: bool,
        after_use: u32,
    ) {
        self.census.decision = VariantDecision {
            methods,
            skip,
            deferred,
            numeric,
            after_use,
            ..VariantDecision::default()
        };
    }

    pub(in crate::interpreter) fn variant_published(
        &mut self,
        module: Maybe<&crate::VbcModule>,
        after_make: u32,
        type_id: TypeId,
        tag: u32,
        arity: u32,
    ) {
        let l = &mut self.census;
        let k = VariantDecline {
            origin: self.census_origin,
            after_make,
            type_id,
            tag,
            arity,
            decision: l.decision,
            fresh_step: None,
        };
        if k.decision.reason == VariantRefusal::Unclassified {
            l.variant_losses = l.variant_losses.saturating_add(1);
            return;
        }
        if let Some((n, _)) = l.variants.get_mut(&k) {
            if let Some(next) = n.checked_add(1) {
                *n = next;
                return;
            }
        } else if l.variants.len() < MAX_VARIANTS && l.variants.try_reserve(1).is_ok() {
            // Analyse each observed site only once. Evidence annotates the
            // report without affecting the grouping key or dispatch policy.
            let evidence = k.origin.filter(|_| !l.mixed_variant_images).and_then(|o| {
                ownership::inspect(
                    module?,
                    o.caller?,
                    o.return_pc?,
                    o.function_id,
                    after_make,
                    (type_id, tag, arity),
                )
            });
            l.variants.insert(k, (1, evidence));
            return;
        }
        l.variant_losses = l.variant_losses.saturating_add(1);
    }

    /// Completed direct native calls share the bounded scheduling ledger.
    /// The dispatch origin records the opcode PC before its operands are read.
    #[cfg(feature = "dispatch_samples")]
    pub(crate) fn census_direct_exit(
        &mut self,
        caller: Maybe<FunctionId>,
        resume_pc: u32,
        target: FunctionId,
        reason: &'static str,
    ) {
        let Some(origin) = self
            .census_origin
            .filter(|site| Some(site.function_id) == caller && site.pc < resume_pc)
        else {
            self.census.iteration_losses = self.census.iteration_losses.saturating_add(1);
            return;
        };
        self.census_iteration_probe(origin.function_id, origin.pc, target, reason);
    }

    pub(crate) fn census_iteration_probe(
        &mut self,
        caller: FunctionId,
        header: u32,
        target: FunctionId,
        reason: &'static str,
    ) {
        self.record_probe(caller, header, target, reason, 1);
    }

    /// A closed scope starts at New, before any physical method frame.
    /// Include that paid instruction, the prefix, full turns, terminal
    /// test and cleanup once. Only productive backedges count as turns.
    pub(in crate::interpreter) fn census_closed_iteration(
        &mut self,
        caller: FunctionId,
        header: u32,
        target: FunctionId,
        turns: u16,
        steps: u64,
        uses_flow: bool,
    ) {
        // The producer requires at least one productive turn. The Flow
        // rows are a subset of these totals, never additional charges.
        debug_assert!(turns > 0 && steps > 0);
        for (total, flow, amount) in [
            ("iteration_closed_owner", "iteration_closed_flow_owner", 1),
            (
                "iteration_closed_turns",
                "iteration_closed_flow_turns",
                u64::from(turns),
            ),
            (
                "iteration_closed_steps",
                "iteration_closed_flow_steps",
                steps,
            ),
        ] {
            self.record_probe(caller, header, target, total, amount);
            if uses_flow {
                self.record_probe(caller, header, target, flow, amount);
            }
        }
    }

    pub(in crate::interpreter) fn record_probe(
        &mut self,
        caller: FunctionId,
        header: u32,
        target: FunctionId,
        reason: &'static str,
        amount: u64,
    ) {
        let ledger = &mut self.census;
        let key = IterationProbe {
            caller,
            header,
            target,
            reason,
        };
        if let Some(count) = ledger.iteration_probes.get_mut(&key) {
            if let Some(next) = count.checked_add(amount) {
                *count = next;
                return;
            }
        } else if ledger.iteration_probes.len() < MAX_ITERATION_RUNS
            && ledger.iteration_probes.try_reserve(1).is_ok()
        {
            ledger.iteration_probes.insert(key, amount);
            return;
        }
        ledger.iteration_losses = ledger.iteration_losses.saturating_add(1);
    }

    pub(in crate::interpreter) fn census_iteration_batch(&mut self, turns: u16, run: IterationRun) {
        debug_assert_ne!(turns, 0);
        let ledger = &mut self.census;
        ledger.iteration_batches = ledger.iteration_batches.saturating_add(1);
        ledger.elided_method_frames = ledger.elided_method_frames.saturating_add(u64::from(turns));
        if run.projected_turns != turns
            || run.full_turns > turns
            || turns - run.full_turns > 1
            || turns > run.requested_turns
            || run.carried_turns >= turns
            || run.saved_writes < u32::from(run.carried_turns)
            || (run.carried_turns == 0 && (run.forwarded_lanes != 0 || run.saved_writes != 0))
        {
            ledger.iteration_losses = ledger.iteration_losses.saturating_add(1);
            return;
        }
        if let Some(count) = ledger.iteration_runs.get_mut(&run) {
            if let Some(next) = count.checked_add(1) {
                *count = next;
                return;
            }
        } else if ledger.iteration_runs.len() < MAX_ITERATION_RUNS
            && ledger.iteration_runs.try_reserve(1).is_ok()
        {
            ledger.iteration_runs.insert(run, 1);
            return;
        }
        ledger.iteration_losses = ledger.iteration_losses.saturating_add(1);
    }

    pub(in crate::interpreter) fn census_terminal_return(&mut self) {
        let ledger = &mut self.census;
        ledger.elided_method_frames = ledger.elided_method_frames.saturating_add(1);
        let count = &mut ledger.iteration_early_exits.terminal_committed;
        *count = count.saturating_add(1);
    }

    pub(in crate::interpreter) fn census_early_exits(&mut self) -> &mut IterationEarlyExits {
        &mut self.census.iteration_early_exits
    }

    pub(in crate::interpreter) fn census_materialized_method(&mut self) {
        let ledger = &mut self.census;
        ledger.materialized_method_frames = ledger.materialized_method_frames.saturating_add(1);
    }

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
        if let Some(next) = ledger.reissues.checked_add(1) {
            ledger.reissues = next;
        } else {
            ledger.dropped = ledger.dropped.saturating_add(1);
        }
        let Some(issue) = self
            .objects
            .census_slot(object.as_ptr(), false)
            .and_then(Option::as_mut)
        else {
            if ledger.dropped == 0 {
                ledger.mismatches = ledger.mismatches.saturating_add(1);
            }
            return;
        };
        if issue.epoch != object.epoch()
            || issue.generation == object.generation()
            || issue.size != object.size()
        {
            ledger.mismatches = ledger.mismatches.saturating_add(1);
            return;
        }
        issue.generation = object.generation();
        issue.transfer = self
            .census_origin
            .and_then(|origin| ledger.transfer(origin));
        if self.census_origin.is_some() && issue.transfer.is_none() {
            issue.transfer = Some(LOST_TRANSFER);
            ledger.dropped = ledger.dropped.saturating_add(1);
        }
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
            iteration_batches: ledger.iteration_batches,
            iteration_early_exits: ledger.iteration_early_exits,
            elided_method_frames: ledger.elided_method_frames,
            materialized_method_frames: ledger.materialized_method_frames,
            closed_flow_version: 1,
            iteration_probes: List::new(),
            iteration_runs: List::new(),
            iteration_losses: ledger.iteration_losses,
            rows: List::new(),
            traffic: List::new(),
            variant_declines: List::new(),
            variant_losses: ledger.variant_losses,
        };
        if report
            .iteration_probes
            .try_reserve_exact(ledger.iteration_probes.len())
            .is_ok()
        {
            report
                .iteration_probes
                .extend(ledger.iteration_probes.iter().map(|(k, n)| (*k, *n)));
        } else {
            report.iteration_losses = report.iteration_losses.saturating_add(1);
        }
        if report
            .iteration_runs
            .try_reserve_exact(ledger.iteration_runs.len())
            .is_ok()
        {
            report
                .iteration_runs
                .extend(ledger.iteration_runs.iter().map(|(k, n)| (*k, *n)));
        } else {
            report.iteration_losses = u64::MAX;
        }
        if report
            .variant_declines
            .try_reserve_exact(ledger.variants.len())
            .is_ok()
        {
            report
                .variant_declines
                .extend(ledger.variants.iter().map(|(k, (n, evidence))| {
                    (VariantDecline { fresh_step: *evidence, ..*k }, *n)
                }));
        } else {
            report.variant_losses = u64::MAX;
        }
        let mut groups = IndexMap::<Group, usize>::new();
        for (object, issue) in self.objects.issued() {
            if !issue.matches(&object) {
                report.mismatches = report.mismatches.saturating_add(1);
                continue;
            }
            if issue.transfer == Some(LOST_TRANSFER) {
                // Already counted as dropped at transfer time. Keep the
                // producer for retirement but never claim a live origin.
                continue;
            }
            let key = Group {
                site: issue.site,
                transfer: issue.transfer,
                type_id: object.type_id(),
                size: issue.size,
            };
            if let Some(count) = groups.get_mut(&key) {
                *count += 1;
            } else if groups.len() < MAX_GROUPS && groups.try_reserve(1).is_ok() {
                groups.insert(key, 1);
            } else {
                report.dropped = report.dropped.saturating_add(1);
                continue;
            }
            // A subset of the live registry, already bounded by heap size.
            report.tracked_bytes += OBJECT_HEADER_SIZE + issue.size as usize;
            report.tracked_objects += 1;
        }
        if report.rows.try_reserve_exact(groups.len()).is_err() {
            report.dropped = report.dropped.saturating_add(report.tracked_objects as u64);
            report.tracked_objects = 0;
            report.tracked_bytes = 0;
            return report;
        }
        for (group, count) in groups {
            let (_, producer) = ledger
                .sites
                .get_index(group.site.get() as usize - 1)
                .expect("append-only producer table");
            let reissued = group.transfer.map(|id| {
                *ledger
                    .transfers
                    .get_index(id.get() as usize - 1)
                    .expect("append-only transfer table")
            });
            let object_bytes = OBJECT_HEADER_SIZE + group.size as usize;
            report.rows.push(HeapCensusRow {
                type_id: group.type_id,
                object_bytes,
                bytes: object_bytes * count,
                objects: count,
                file: producer.file,
                line: producer.line,
                origin: producer.origin,
                reissued,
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
        let mut retired_bytes = 0u64;
        for row in ledger.sites.values() {
            let (Some(objects), Some(bytes), Some(retired), Some(freed)) = (
                total.objects.checked_add(row.objects),
                total.bytes.checked_add(row.bytes),
                total.retired.checked_add(row.retired_objects),
                retired_bytes.checked_add(row.retired_bytes),
            ) else {
                report.mismatches = report.mismatches.saturating_add(1);
                return report;
            };
            total = Totals {
                objects,
                bytes,
                retired,
            };
            retired_bytes = freed;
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
            && report.iteration_losses == 0
            && report.variant_losses == 0
            && stats.objects.checked_sub(base.objects) == Some(total.objects)
            && stats.bytes.checked_sub(base.bytes) == Some(total.bytes)
            && stats.retired.checked_sub(base.retired) == Some(total.retired)
            && total.objects.checked_sub(total.retired) == Some(report.live_objects as u64)
            && total.bytes.checked_sub(retired_bytes) == Some(report.live_bytes as u64)
            && report.mismatches == 0
            && report.tracked_bytes == report.live_bytes
            && report.tracked_objects == report.live_objects
            && ledger.live == report.live_objects;
        // Distinct allocation types can converge on the same live type
        // after a transfer. Merge these groups using the public identity.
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
