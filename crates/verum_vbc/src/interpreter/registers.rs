//! Register file management.
//!
//! VBC uses a register-based architecture where each function has a fixed
//! number of registers allocated at compile time. The register file is
//! a growable array shared across all call frames.
//!
//! # Layout
//!
//! ```text
//! ┌────────────────────────────────────────────────────────────────────────┐
//! │ REGISTER FILE │
//! ├────────────────────────────────────────────────────────────────────────┤
//! │ Frame 0 (base=0) │ Frame 1 (base=16) │ Frame 2 (base=48) │ ... │
//! │ [r0..r15] │ [r0..r31] │ [r0..r7] │ │
//! └────────────────────────────────────────────────────────────────────────┘
//! ```
//!
//! Each frame's registers are accessed relative to a base offset.

mod frame_slots;
pub(super) use frame_slots::{FrameSlots, SlotSet};
mod native_scalar;
pub(super) use native_scalar::{NativeScalarCell, NativeScalarLayout};
mod task_pages;
pub(super) use task_pages::TaskRegisters;
use task_pages::RegisterPages;

use crate::instruction::{Reg, RegRange};
use crate::value::Value;
use super::env_flags::{self, Flag};
use verum_common::Maybe;

/// Default initial capacity for register file.
const INITIAL_CAPACITY: usize = 1024;

/// Maximum register file size (to prevent runaway allocation).
pub const MAX_SIZE: usize = 16 * 1024 * 1024; // 16M registers = 128MB

/// Bounded ring of recently retired exposed scalar cell addresses for UAF detection.
const MAX_RETIRED_SCALAR_ADDRESSES: usize = 4096;

/// Maximum generation value before overflow triggers epoch advancement.
/// Matches spec: GEN_MAX = 0xFFFF_FFFE (leaves room for wraparound detection).
pub const GEN_MAX: u32 = 0xFFFF_FFFE;

/// Initial generation value for fresh allocations.
/// Matches spec: GEN_INITIAL = 1 (0 means unallocated/invalid).
pub const GEN_INITIAL: u32 = 1;

/// Sentinel generation value indicating no CBGR check needed (Tier 1/2).
/// Uses 0x7FFE to stay within NaN-boxing range while being distinct from valid generations.
pub const GEN_NO_CHECK: u32 = 0x7FFE;

// The packed carrier reserves one residue in each 22-bit window. Keep
// the full slot generation monotonic within its epoch, including the high
// bits. A batch must skip the marker even if it ends *past* the marker.
const REGREF_MASK: u32 = (1 << crate::value::CBGR_REGREF_GEN_BITS) - 1;
// LoopFrames has the largest schedule: callee, transfer, productive
// pushes/pops and drops, then the exit push/pop and drop.
const MAX_BATCH: u32 = 4 * u16::MAX as u32 + 5;
// Such a batch crosses at most one marker. A marker cannot occur close
// enough to GEN_MAX to affect *any* same-epoch headroom check.
const _: () = assert!(MAX_BATCH < (GEN_MAX & REGREF_MASK) - GEN_NO_CHECK);

#[inline(always)]
fn advance_generation(current: u32, steps: u32) -> u32 {
    debug_assert!(steps <= MAX_BATCH);
    // A one-step frame update may temporarily reach GEN_MAX + 1.
    let end = current + steps;
    let distance = end.wrapping_sub(GEN_NO_CHECK) & REGREF_MASK;
    end + u32::from(distance < steps)
}

/// Same-epoch prediction for a release receipt. Rollover needs a new
/// proof, even if the slot still contains the expected bits.
#[inline]
pub(super) fn after_typed_drop(
    (generation, epoch): (u32, u16),
    dropped: bool,
) -> Maybe<(u32, u16)> {
    let steps = u32::from(dropped);
    (generation <= GEN_MAX - steps).then(|| (advance_generation(generation, steps), epoch))
}

// A frame may retire several slots at GEN_MAX. Keep the common loop
// independent of epoch storage. Finish the rare rollover before publishing.
#[inline(always)]
fn step_generation(generation: &mut u32) -> bool {
    *generation = advance_generation(*generation, 1);
    *generation > GEN_MAX
}

#[inline]
fn step_slots(generations: &mut [u32], epochs: &mut [u16], global: &mut u64) {
    let mut rolled = false;
    for generation in &mut *generations {
        rolled |= step_generation(generation);
    }
    if rolled {
        finish_rollover(generations, epochs, global);
    }
}

#[cold]
fn finish_rollover(generations: &mut [u32], epochs: &mut [u16], global: &mut u64) {
    debug_assert_eq!(generations.len(), epochs.len());
    for (generation, epoch) in generations.iter_mut().zip(epochs) {
        if *generation > GEN_MAX {
            *generation = GEN_INITIAL;
            *epoch = epoch.wrapping_add(1);
            *global = global.wrapping_add(1);
        }
    }
}

/// Register file - storage for all registers across frames.
///
/// Each task addresses a frame by its logical `base + reg.0`. A single
/// active stack uses contiguous slots. When tasks exchange their stacks,
/// their pages keep stable physical slots for outstanding CBGR references.
///
/// # CBGR Generation and Epoch Tracking
///
/// Each register slot has associated generation and epoch counters used by
/// the CBGR (Capability-Based Generational References) system:
///
/// - **Generation (32-bit)**: Bumped when variable goes out of scope
/// - **Epoch (16-bit)**: Incremented when generation overflows, prevents ABA problem
///
/// When a variable goes out of scope, its slot's generation is bumped,
/// invalidating any references that captured the old generation.
/// If generation would overflow GEN_MAX, epoch is incremented instead.
///
/// CBGR register-level tracking: each register slot has a generation counter. On reassignment,
/// generation increments, invalidating references that captured the old generation. ThinRef<T>
/// is 16 bytes (ptr + generation + epoch_caps); FatRef<T> is 24 bytes (adds len). Tier 0 checks
/// compare reference generation vs allocation generation at ~15ns per deref.
#[derive(Debug)]
pub struct RegisterFile {
    /// Register storage.
    registers: Vec<Value>,
    native_scalars: verum_common::Map<u32, native_scalar::NativeScalarCell>,
    /// Live exposed native scalar cell addresses -> declared `(CType, width)`.
    live_scalar_addresses: verum_common::Map<usize, (crate::module::CType, u8)>,
    /// Bounded set + ring of retired exposed scalar addresses to detect raw UAF.
    retired_scalar_addresses: verum_common::Set<usize>,
    retired_scalar_ring: verum_common::List<usize>,
    retired_scalar_cursor: usize,

    /// CBGR generation counter per register slot.
    /// Parallel to `registers`: `slot_generations[i]` is the generation for `registers[i]`.
    /// Bumped when a variable goes out of scope to invalidate dangling references.
    slot_generations: Vec<u32>,

    /// CBGR epoch counter per register slot.
    /// Parallel to `registers`: `slot_epochs[i]` is the epoch for `registers[i]`.
    /// Incremented when generation would overflow, preventing ABA problem.
    slot_epochs: Vec<u16>,

    /// Current top (next free position).
    top: usize,

    /// Allocated on the first task switch. Register references keep a stable
    /// physical slot while each runnable has its own logical call stack.
    pages: Option<RegisterPages>,

    /// A successful ordinary write or call can establish that logical slots
    /// are physical slots, no native cell shadows a value, and the process
    /// write trap is off. Revoke before adding a cell or switching tasks.
    /// False is conservative, including before the first lazy flag lookup.
    direct_access: bool,

    /// Global epoch counter for this register file.
    /// Incremented when any slot's generation overflows.
    global_epoch: u64,
}

impl Default for RegisterFile {
    fn default() -> Self {
        Self::new()
    }
}

/// Lifetimes sharing the inactive register window of a closed loop.
/// Transfer and exit run once each. Only taken calls contribute to the tail.
#[derive(Clone, Copy)]
pub(super) struct LoopFrames {
    pub transfer: u16,
    pub width: u16,
    pub turns: u16,
    pub step_drop: Maybe<Reg>,
    pub exit_drop: Maybe<Reg>,
}

impl LoopFrames {
    /// Charge each push and pop and just the actual slot of each Drop.
    /// The productive and exit paths may retire the same register.
    #[inline]
    fn increments(self, calls: &[u16]) -> impl Iterator<Item = u32> {
        let width = usize::from(self.width);
        let step = self.step_drop.map(|r| usize::from(r.0));
        let exit = self.exit_drop.map(|r| usize::from(r.0));
        let turns = u32::from(self.turns);
        (0..width.max(calls.len())).map(move |i| {
            let callee = u32::from(calls.get(i).copied().unwrap_or_default());
            if i >= width {
                return callee;
            }
            let transfer = 2 * u32::from(i < usize::from(self.transfer));
            let drops = turns * u32::from(step == Some(i)) + u32::from(exit == Some(i));
            callee + transfer + 2 * (turns + 1) + drops
        })
    }
}

impl RegisterFile {
    /// Creates a new register file with default capacity.
    pub fn new() -> Self {
        Self::with_capacity(INITIAL_CAPACITY)
    }

    /// Creates a new register file with the specified capacity.
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            registers: vec![Value::unit(); capacity],
            native_scalars: verum_common::Map::new(),
            live_scalar_addresses: verum_common::Map::new(),
            retired_scalar_addresses: verum_common::Set::new(),
            retired_scalar_ring: verum_common::List::new(),
            retired_scalar_cursor: 0,
            slot_generations: vec![GEN_INITIAL; capacity],
            slot_epochs: vec![0u16; capacity],
            top: 0,
            pages: None,
            direct_access: false,
            global_epoch: 0,
        }
    }

    /// Preserve the physical demand from reserve() and the fixed
    /// guest slot limit, just as for ordinary interpreted calls.
    pub(crate) fn frame_overflow(depth: usize) -> super::InterpreterError {
        super::InterpreterError::StackOverflow { depth, max_depth: MAX_SIZE }
    }

    /// Register capacity available to an elided call chain without
    /// publishing frames or changing any slot generations.
    #[inline]
    pub(crate) fn frame_room(&self) -> usize {
        let limit = self.pages.as_ref().map_or(MAX_SIZE, RegisterPages::active_limit);
        limit.saturating_sub(self.top)
    }

    /// Fallibly allocates registers for a new frame.
    ///
    /// Returns the base offset for the frame's registers, or the
    /// would-be register count when the request would exceed
    /// [`MAX_SIZE`]. Callers that have an error channel should prefer
    /// this variant — a pathological input (deeply-nested recursion,
    /// a corrupted bytecode with an inflated register_count) would
    /// otherwise bring down the whole interpreter.
    pub fn try_push_frame(&mut self, count: u16) -> Result<u32, usize> {
        let base = self.top as u32;
        let new_top = self.top + count as usize;

        if new_top > MAX_SIZE {
            return Err(new_top);
        }

        let required = match &mut self.pages {
            Some(pages) => pages.reserve(new_top)?,
            None => new_top,
        };
        if required > self.registers.len() {
            let new_size = (required * 2).min(MAX_SIZE);
            self.registers.resize(new_size, Value::unit());
            self.slot_generations.resize(new_size, GEN_INITIAL);
            self.slot_epochs.resize(new_size, 0);
        }

        // Initialize registers to unit and bump generations.
        // Bumping (rather than resetting) ensures that CBGR register refs
        // captured from a previous frame occupying these slots are invalidated.
        if let Some(pages) = &self.pages {
            for range in pages.ranges(self.top, new_top) {
                self.registers[range.clone()].fill(Value::unit());
                step_slots(
                    &mut self.slot_generations[range.clone()],
                    &mut self.slot_epochs[range],
                    &mut self.global_epoch,
                );
            }
        } else {
            self.initialize_flat_frame(new_top, 0);
        }
        self.top = new_top;
        Ok(base)
    }

    /// Argument slots start a new lifetime even when their initial value is supplied.
    #[inline]
    fn initialize_flat_frame(&mut self, new_top: usize, supplied: usize) {
        self.registers[self.top + supplied..new_top].fill(Value::unit());
        step_slots(
            &mut self.slot_generations[self.top..new_top],
            &mut self.slot_epochs[self.top..new_top],
            &mut self.global_epoch,
        );
    }

    #[inline]
    fn flat_slots(&self) -> bool {
        self.pages.is_none() && self.native_scalars.is_empty()
    }

    // A zero-argument entry can reach its ownership checks before the
    // first mapped write. Use the same predicate as the write path and
    // never bypass a live scalar cell, task mapping or register trap.
    pub(super) fn prepare_entry(&mut self) {
        self.direct_access = self.flat_slots() && !env_flags::is_set(Flag::TrapSelfref);
    }

    #[inline(always)]
    pub(super) fn direct_access(&self) -> bool {
        debug_assert!(!self.direct_access || self.flat_slots());
        self.direct_access
    }

    /// Check all roots at a single observation point. A stale or unchecked
    /// reference still mentions the slot. Never carry this answer across a
    /// write, callback, frame transition or change of register mapping.
    pub(super) fn no_slot_refs<const N: usize>(&self, base: u32, roots: [Reg; N]) -> bool {
        if self.top > 1024 || !self.direct_access() {
            return false;
        }
        // On this path physical and logical indices coincide, no native
        // scalar shadows a Value and the current stack is the whole file.
        let slots = roots.map(|reg| base.saturating_add(u32::from(reg.0)));
        if slots.iter().any(|&slot| slot as usize >= self.top) {
            return false;
        }
        self.registers[..self.top]
            .iter()
            .all(|v| !v.is_cbgr_regref() || !slots.contains(&v.cbgr_regref_abs()))
    }

    /// Commit consecutive scalar retirements of a single live slot from
    /// a private register image. All intermediate versions must be dead.
    /// Epoch rollover, task mappings and native scalar addresses require
    /// ordinary per-retirement processing. A refusal has no side effects.
    #[inline]
    pub(super) fn try_retire_repeated_scalar(&mut self, slot: u32, drops: u16) -> bool {
        let idx = slot as usize;
        if drops == 0 || idx >= self.top || !self.direct_access() || !self.flat_slots() {
            return false;
        }
        let generation = &mut self.slot_generations[idx];
        if *generation > GEN_MAX - u32::from(drops) {
            return false;
        }
        *generation = advance_generation(*generation, u32::from(drops));
        self.registers[idx] = Value::unit();
        true
    }

    /// Account for complete, non-overlapping lifetimes immediately above the
    /// current frame. A checked scalar region supplies one increment per push,
    /// pop and typed retirement. No references, external addresses or pending
    /// observers may cross these calls. Leave generation rollover (including
    /// per-slot and global epochs), growth and paged storage to normal dispatch.
    #[inline]
    pub(super) fn try_retire_scalar_frames(&mut self, base: u32, increments: &[u16]) -> bool {
        if !self.direct_access() || base as usize != self.top {
            return false;
        }
        let end = self.top + increments.len();
        if end > self.registers.len().min(MAX_SIZE) {
            return false;
        }
        let generations = &mut self.slot_generations[self.top..end];
        if generations.iter().zip(increments).any(|(&gen_id, &delta)| {
            gen_id > GEN_MAX - u32::from(delta)
        }) {
            return false;
        }
        for (generation, &delta) in generations.iter_mut().zip(increments) {
            *generation = advance_generation(*generation, u32::from(delta));
        }
        true
    }

    /// Reserve generation headroom, without changing the register top. Each
    /// hidden lifetime has a push, a pop and at most one typed retirement.
    #[inline]
    pub(super) fn can_repeat_frame(&self, base: u32, width: u16, turns: u16) -> bool {
        let end = self.top + usize::from(width);
        self.direct_access()
            && base as usize == self.top
            && end <= self.registers.len().min(MAX_SIZE)
            && self.slot_generations[self.top..end]
                .iter()
                .all(|&g| g <= GEN_MAX - 3 * u32::from(turns))
    }

    /// Check the entire schedule before publishing an owner, store or loan.
    /// Every delta is nonnegative, so the final sum bounds every prefix.
    #[inline]
    pub(super) fn can_retire_loop(&self, base: u32, frames: LoopFrames, calls: &[u16]) -> bool {
        let end = self.top + usize::from(frames.width).max(calls.len());
        self.direct_access()
            && base as usize == self.top
            && frames.transfer <= frames.width
            && frames.step_drop.is_none_or(|r| r.0 < frames.width)
            && frames.exit_drop.is_none_or(|r| r.0 < frames.width)
            && end <= self.registers.len().min(MAX_SIZE)
            && self.slot_generations[self.top..end]
                .iter()
                .zip(frames.increments(calls))
                .all(|(&g, delta)| g <= GEN_MAX - delta)
    }

    /// The same sealed schedule was checked immediately before committing
    /// the store journal. No reentry or register growth can intervene.
    #[inline]
    pub(super) fn retire_loop(&mut self, frames: LoopFrames, calls: &[u16]) {
        debug_assert!(self.can_retire_loop(self.top as u32, frames, calls));
        let slots = &mut self.slot_generations[self.top..];
        for (generation, delta) in slots.iter_mut().zip(frames.increments(calls)) {
            *generation = advance_generation(*generation, delta);
        }
        // Only the producer publishes a final frame. A wider virtual callee
        // invalidates old references but never writes physical values.
        self.registers[self.top..self.top + usize::from(frames.width)].fill(Value::unit());
    }

    /// Publish the inactive window once, before any dispatch or reentry.
    /// Only the final values survive, but every lifetime invalidates old refs.
    #[inline]
    pub(super) fn retire_repeated_frame(
        &mut self, base: u32, width: u16, turns: u16, drop: Option<Reg>,
    ) {
        debug_assert!(self.can_repeat_frame(base, width, turns));
        let end = self.top + usize::from(width);
        let slots = &mut self.slot_generations[self.top..end];
        for g in slots.iter_mut() {
            *g = advance_generation(*g, 2 * u32::from(turns));
        }
        if let Some(r) = drop {
            let slot = &mut slots[usize::from(r.0)];
            *slot = advance_generation(*slot, u32::from(turns));
        }
        self.registers[self.top..end].fill(Value::unit());
    }

    /// Seed a call in already allocated, contiguous storage. The receiver,
    /// if present, is the selected value or borrow, not its source register.
    /// On refusal no slot or generation changes.
    #[inline]
    pub(super) fn try_push_call(
        &mut self,
        caller: u32,
        callee: u32,
        count: u16,
        args: RegRange,
        receiver: Maybe<Value>,
    ) -> bool {
        let arguments = usize::from(args.count);
        let prefix = usize::from(receiver.is_some());
        let supplied = prefix + arguments;
        let new_top = self.top + usize::from(count);
        if callee as usize != self.top
            || caller > callee
            || supplied > usize::from(count)
            || new_top > self.registers.len().min(MAX_SIZE)
            || (!self.direct_access()
                && (!self.flat_slots() || env_flags::is_set(Flag::TrapSelfref)))
        {
            return false;
        }
        // An empty range has no source operand. Its encoded start need not
        // designate a live slot, even when the caller has no registers.
        let start = if arguments == 0 { 0 } else { caller as usize + usize::from(args.start.0) };
        if start + arguments > self.top {
            return false;
        }
        // A Call transfers the register bits, including any CBGR reference.
        // The arguments cannot overlap the callee's fresh slots.
        let (live, fresh) = self.registers.split_at_mut(self.top);
        if let Some(value) = receiver {
            fresh[0] = value;
        }
        // Fuse seeding, clearing and generation updates for short frames
        // with locals. Keep bulk transfers for full or wider windows.
        const INLINE_SLOTS: usize = 64 / size_of::<Value>();
        if usize::from(count) <= INLINE_SLOTS && supplied < usize::from(count) {
            let frame = &mut fresh[prefix..usize::from(count)];
            let generations = &mut self.slot_generations[self.top..new_top];
            let mut rolled = receiver.is_some() && step_generation(&mut generations[0]);
            let mut values = live[start..start + arguments].iter().copied();
            for (slot, generation) in frame.iter_mut().zip(&mut generations[prefix..]) {
                *slot = values.next().unwrap_or_else(Value::unit);
                rolled |= step_generation(generation);
            }
            if rolled {
                finish_rollover(
                    generations,
                    &mut self.slot_epochs[self.top..new_top],
                    &mut self.global_epoch,
                );
            }
        } else {
            if arguments != 0 {
                fresh[prefix..supplied].copy_from_slice(&live[start..start + arguments]);
            }
            self.initialize_flat_frame(new_top, supplied);
        }
        self.top = new_top;
        self.direct_access = true;
        true
    }

    /// Allocates registers for a new frame.
    ///
    /// Returns the base offset for the frame's registers.
    ///
    /// # Panics
    ///
    /// Panics if the register file exceeds [`MAX_SIZE`]. Prefer
    /// [`try_push_frame`][Self::try_push_frame] when the caller has
    /// an error channel — the panic here signals a corrupted module
    /// or a runaway recursion that the interpreter has no way to
    /// recover from locally.
    pub fn push_frame(&mut self, count: u16) -> u32 {
        self.try_push_frame(count).unwrap_or_else(|new_top| {
            panic!(
                "Register file overflow: requested {} registers, max {}",
                new_top, MAX_SIZE
            )
        })
    }

    /// Releases registers from the current frame.
    ///
    /// Bumps generations of all popped slots so that any CBGR register refs
    /// pointing to them become stale (generation mismatch). Then sets top back.
    #[inline]
    pub fn pop_frame(&mut self, base: u32) {
        debug_assert!(
            (base as usize) <= self.top,
            "Invalid frame base {} (top: {})",
            base,
            self.top
        );
        self.retire_frame_slots(base, self.top, base as usize);
        self.top = base as usize;
    }

    /// Replace a validated frame after reserving any additional slots. The
    /// source range starts at or above the destination. Even through task
    /// pages logical slots never alias, so a forward transfer is sufficient.
    pub(super) fn replace_tail_frame(&mut self, base: u32, old: u16, new: u16, args: RegRange) {
        let first = base as usize;
        let old_end = first + usize::from(old);
        let end = first + usize::from(new);
        let count = usize::from(args.count);
        debug_assert_eq!(self.top, old_end.max(end));
        debug_assert!(count <= usize::from(new));
        debug_assert!(count == 0 || usize::from(args.start.0) + count <= usize::from(old));

        if self.flat_slots() {
            if count != 0 {
                let src = first + usize::from(args.start.0);
                self.registers.copy_within(src..src + count, first);
            }
        } else {
            // Read through any old native cell, but publish directly into
            // the new slot. The old cell expires with its original frame.
            for offset in 0..u16::from(args.count) {
                let value = self.get(base, Reg(args.start.0 + offset));
                let slot = self.physical_slot(base + u32::from(offset)) as usize;
                self.registers[slot] = value;
            }
        }
        // Retire even reused arguments. References to the former invocation
        // must not grant access to the new frame at the same physical slot.
        self.retire_frame_slots(base, old_end, end);
        // Any extra slots above old_end were initialized by try_push_frame.
        let clear_end = end.min(old_end);
        if let Some(pages) = &mut self.pages {
            for range in pages.ranges(first + count, clear_end) {
                self.registers[range].fill(Value::unit());
            }
        } else {
            self.registers[first + count..clear_end].fill(Value::unit());
        }
        self.top = end;
    }

    #[inline]
    fn retire_frame_slots(&mut self, base: u32, end: usize, retained_top: usize) {
        if self.flat_slots() {
            step_slots(
                &mut self.slot_generations[base as usize..end],
                &mut self.slot_epochs[base as usize..end],
                &mut self.global_epoch,
            );
        } else {
            self.retire_mapped_slots(base, end, retained_top);
        }
    }

    #[inline(never)]
    fn retire_mapped_slots(&mut self, base: u32, end: usize, retained_top: usize) {
        if let Some(pages) = &mut self.pages {
            let mut retired = verum_common::List::new();
            for range in pages.ranges(base as usize, end) {
                if !self.native_scalars.is_empty() {
                    self.native_scalars.retain(|slot, cell| {
                        let drop_it = range.contains(&(*slot as usize));
                        if drop_it {
                            retired.push(cell.address() as usize);
                        }
                        !drop_it
                    });
                }
                step_slots(
                    &mut self.slot_generations[range.clone()],
                    &mut self.slot_epochs[range],
                    &mut self.global_epoch,
                );
            }
            // Tail replacement can retain a prefix of the retired frame,
            // or already have reserved pages beyond it for additional locals.
            if retained_top < end {
                pages.truncate(retained_top);
            }
            for addr in retired {
                self.retire_scalar_address(addr);
            }
        } else {
            let mut retired = verum_common::List::new();
            if !self.native_scalars.is_empty() {
                self.native_scalars.retain(|slot, cell| {
                    let drop_it = *slot >= base;
                    if drop_it {
                        retired.push(cell.address() as usize);
                    }
                    !drop_it
                });
            }
            step_slots(
                &mut self.slot_generations[base as usize..end],
                &mut self.slot_epochs[base as usize..end],
                &mut self.global_epoch,
            );
            for addr in retired {
                self.retire_scalar_address(addr);
            }
        }
    }

    /// Visit every live register `Value` across the active stack and all
    /// suspended task pages, excluding dead/popped slots above `top` (T6606).
    pub(super) fn visit_live_values(&self, mut f: impl FnMut(Value)) {
        if let Some(pages) = &self.pages {
            pages.visit_all_live_ranges(|range| {
                let end = range.end.min(self.registers.len());
                if range.start < end {
                    for &val in &self.registers[range.start..end] {
                        f(val);
                    }
                }
            });
        } else {
            let end = self.top.min(self.registers.len());
            for &val in &self.registers[..end] {
                f(val);
            }
        }
    }

    pub(super) fn switch_task(&mut self, next: &mut TaskRegisters) {
        self.direct_access = false;
        let pages = self.pages.get_or_insert_with(|| RegisterPages::from_root(self.top));
        std::mem::swap(&mut pages.active, &mut next.pages);
        std::mem::swap(&mut self.top, &mut next.top);
    }

    #[inline]
    pub(super) fn physical_slot(&self, logical: u32) -> u32 {
        self.pages.as_ref().map_or(logical, |pages| pages.slot(logical as usize) as u32)
    }

    #[inline]
    pub(super) fn is_live_slot(&self, physical: u32) -> bool {
        self.pages.as_ref().map_or((physical as usize) < self.top, |p| p.is_live(physical as usize))
    }

    pub(super) fn belongs_to_current_frame(&self, physical: u32, base: u32) -> bool {
        if let Some(pages) = &self.pages {
            pages.ranges(base as usize, self.top).any(|range| range.contains(&(physical as usize)))
        } else {
            base <= physical && (physical as usize) < self.top
        }
    }

    /// Reading an address-exposed native cell can allocate an integer handle.
    /// A runtime bridge may only reuse already materialized register values.
    pub(crate) fn has_native_cell_in_window(&self, base: u32, count: u16) -> bool {
        !self.native_scalars.is_empty() && (0..count).any(|reg| {
            let slot = self.physical_slot(base + u32::from(reg));
            self.native_scalars.contains_key(&slot)
        })
    }

    /// Gets a register value.
    ///
    /// The register is accessed as `base + reg.0`.
    #[inline(always)]
    pub fn get(&self, base: u32, reg: Reg) -> Value {
        let logical = base + u32::from(reg.0);
        if self.direct_access() {
            return self.registers.get(logical as usize)
                .copied()
                .unwrap_or_else(Value::unit);
        }
        self.get_mapped(logical)
    }

    #[inline(never)]
    fn get_mapped(&self, logical: u32) -> Value {
        if self.pages.is_some() && logical as usize >= self.top { return Value::unit(); }
        let idx = self.physical_slot(logical) as usize;
        if idx >= self.registers.len() {
            return Value::unit(); // Return unit for out-of-bounds register reads from bad bytecode
        }
        self.scalar_read(idx, self.registers[idx])
    }

    /// Sets a register value.
    ///
    /// The register is accessed as `base + reg.0`.
    #[inline(always)]
    pub fn set(&mut self, base: u32, reg: Reg, value: Value) {
        let logical = base + u32::from(reg.0);
        if self.direct_access() {
            if let Some(slot) = self.registers.get_mut(logical as usize) {
                *slot = value;
            }
            return;
        }
        self.set_mapped(logical, base, reg, value);
    }

    #[inline(never)]
    fn set_mapped(&mut self, logical: u32, base: u32, reg: Reg, value: Value) {
        if self.pages.is_some() && logical as usize >= self.top { return; }
        let idx = self.physical_slot(logical) as usize;
        if idx >= self.registers.len() {
            return; // Silently ignore out-of-bounds register writes from bad bytecode
        }
        // SELF-REF WRITE TRAP (#48 corruption forensics, opt-in):
        // catches the exact instruction that stores a CBGR register
        // ref INTO the slot it points at — the self-referential-slot
        // corruption that (pre-guard) recursed primitive dispatch to a
        // process-killing SIGBUS. `VERUM_TRAP_SELFREF=1` prints the
        // write site with a native backtrace and keeps running.
        let trace = env_flags::is_set(Flag::TrapSelfref);
        if trace && value.is_int() {
            let encoded = value.as_i64();
            if encoded < -1 {
                let raw = -(encoded + 1);
                let abs = ((raw & 0xFFFF_FFFF) as u32) & !0x8000_0000;
                if abs as usize == idx && (raw >> 32) != 0 {
                    eprintln!(
                        "[selfref-trap] WRITE ref->abs{} INTO slot {} (base={} reg={}) bits=0x{:x}
{}",
                        abs,
                        idx,
                        base,
                        reg.0,
                        value.to_bits(),
                        std::backtrace::Backtrace::force_capture()
                    );
                }
            }
        }
        self.scalar_write(idx, value);
        self.registers[idx] = value;
        // An incompatible write can retire the last native scalar.
        self.direct_access = !trace && self.flat_slots();
    }

    /// Gets a register value without bounds checking.
    ///
    /// # Safety
    ///
    /// The caller must ensure `base + reg.0 < top`.
    #[inline(always)]
    pub unsafe fn get_unchecked(&self, base: u32, reg: Reg) -> Value {
        let logical = base + u32::from(reg.0);
        debug_assert!((logical as usize) < self.top);
        let idx = self.physical_slot(logical) as usize;
        // SAFETY: Caller guarantees idx is in bounds; debug_assert verifies in debug.
        self.scalar_read(idx, unsafe { *self.registers.get_unchecked(idx) })
    }

    /// Sets a register value without bounds checking.
    ///
    /// # Safety
    ///
    /// The caller must ensure `base + reg.0 < top`.
    #[inline(always)]
    pub unsafe fn set_unchecked(&mut self, base: u32, reg: Reg, value: Value) {
        let logical = base + u32::from(reg.0);
        debug_assert!((logical as usize) < self.top);
        let idx = self.physical_slot(logical) as usize;
        // SAFETY: Caller guarantees idx is in bounds; debug_assert verifies in debug.
        self.scalar_write(idx, value);
        unsafe {
            *self.registers.get_unchecked_mut(idx) = value;
        }
    }

    /// Gets a register value by absolute index (no base offset).
    ///
    /// Used for mutable reference dereferencing where the absolute register
    /// index is stored as the reference value.
    #[inline(always)]
    pub fn get_absolute(&self, abs_index: u32) -> Value {
        let idx = abs_index as usize;
        debug_assert!(
            self.is_live_slot(abs_index),
            "Absolute register index {} out of bounds",
            abs_index
        );
        self.scalar_read(idx, self.registers[idx])
    }

    /// Address a live slot for one VM instruction. A register-file resize
    /// invalidates the address, so it must never leave the dispatch operation.
    pub(crate) fn live_slot_mut(&mut self, index: u32) -> Option<&mut Value> {
        (self.is_live_slot(index) && !self.native_scalars.contains_key(&index))
            .then(|| &mut self.registers[index as usize])
    }

    // Most programs have no outstanding native scalar addresses. Keep the
    // guard in the register operation and the map probes out of its body.
    #[inline(always)]
    fn scalar_read(&self, index: usize, ordinary: Value) -> Value {
        if self.native_scalars.is_empty() {
            ordinary
        } else {
            self.read_with_native_scalars(index as u32, ordinary)
        }
    }

    #[cold]
    #[inline(never)]
    fn read_with_native_scalars(&self, index: u32, ordinary: Value) -> Value {
        self.native_scalars
            .get(&index)
            .map_or(ordinary, NativeScalarCell::read)
    }

    fn record_live_scalar_address(&mut self, addr: usize, kind: crate::module::CType, width: u8) {
        self.retired_scalar_addresses.remove(&addr);
        self.live_scalar_addresses.insert(addr, (kind, width));
    }

    fn retire_scalar_address(&mut self, addr: usize) {
        self.live_scalar_addresses.remove(&addr);
        if !self.retired_scalar_addresses.insert(addr) {
            return;
        }
        if self.retired_scalar_ring.len() < MAX_RETIRED_SCALAR_ADDRESSES {
            self.retired_scalar_ring.push(addr);
        } else {
            let evicted = self.retired_scalar_ring[self.retired_scalar_cursor];
            self.retired_scalar_ring[self.retired_scalar_cursor] = addr;
            self.retired_scalar_cursor =
                (self.retired_scalar_cursor + 1) % MAX_RETIRED_SCALAR_ADDRESSES;
            if evicted != addr {
                self.retired_scalar_addresses.remove(&evicted);
            }
        }
    }

    #[inline(always)]
    fn scalar_write(&mut self, index: usize, value: Value) {
        if !self.native_scalars.is_empty() {
            self.write_with_native_scalars(index as u32, value);
        }
    }

    #[cold]
    #[inline(never)]
    fn write_with_native_scalars(&mut self, index: u32, value: Value) {
        // A slot reused for a different language value ends the scalar's lifetime.
        if self
            .native_scalars
            .get_mut(&index)
            .is_some_and(|cell| !cell.write(value))
            && let Some(cell) = self.native_scalars.remove(&index)
        {
            self.retire_scalar_address(cell.address() as usize);
        }
    }

    #[cold]
    #[inline(never)]
    fn detach_native_scalar(&mut self, index: u32) {
        if let Some(cell) = self.native_scalars.remove(&index) {
            let addr = cell.address() as usize;
            self.registers[index as usize] = cell.read();
            self.retire_scalar_address(addr);
        }
    }

    pub(super) fn expose_scalar(&mut self, index: u32, kind: crate::module::CType, width: u8)
        -> Option<*mut u8>
    {
        if !self.is_live_slot(index) { return None; }
        if !self.native_scalars.contains_key(&index) {
            let cell = native_scalar::NativeScalarCell::new(kind, width, self.registers[index as usize])?;
            let addr = cell.address() as usize;
            self.direct_access = false;
            self.native_scalars.insert(index, cell);
            self.record_live_scalar_address(addr, kind, width);
        }
        let cell = self.native_scalars.get_mut(&index)?;
        (cell.layout() == (kind, width)).then(|| cell.address())
    }

    pub(super) fn exposed_scalar(&mut self, index: u32) -> Option<(*mut u8, crate::module::CType, u8)> {
        let cell = self.native_scalars.get_mut(&index)?;
        let (kind, width) = cell.layout();
        Some((cell.address(), kind, width))
    }

    pub(super) fn exposed_scalar_at(&self, address: usize) -> Option<(crate::module::CType, u8)> {
        self.live_scalar_addresses.get(&address).copied()
    }

    pub(super) fn is_retired_scalar_address(&self, address: usize) -> bool {
        self.retired_scalar_addresses.contains(&address)
    }

    /// Sets a register value by absolute index (no base offset).
    ///
    /// Used for mutable reference write-through where the absolute register
    /// index is stored as the reference value.
    #[inline(always)]
    pub fn set_absolute(&mut self, abs_index: u32, value: Value) {
        let idx = abs_index as usize;
        debug_assert!(
            self.is_live_slot(abs_index),
            "Absolute register index {} out of bounds",
            abs_index
        );
        self.scalar_write(idx, value);
        self.registers[idx] = value;
    }

    /// Gets the CBGR generation for a register slot by absolute index.
    ///
    /// Used when creating Tier 0 references: the generation at creation time
    /// is embedded in the reference value so it can be validated on dereference.
    #[inline(always)]
    pub fn get_generation(&self, abs_index: u32) -> u32 {
        let idx = abs_index as usize;
        debug_assert!(
            self.is_live_slot(abs_index),
            "Generation index {} out of bounds",
            abs_index
        );
        self.slot_generations[idx]
    }

    /// Bumps the CBGR generation for a register slot by absolute index.
    ///
    /// Called when a variable goes out of scope. Incrementing the generation
    /// invalidates any references that captured the old generation value,
    /// enabling use-after-free detection on subsequent dereferences.
    ///
    /// If generation would exceed GEN_MAX, epoch is incremented instead to prevent
    /// the ABA problem where generation wraps to a previously-used value.
    #[inline(always)]
    pub fn bump_generation(&mut self, abs_index: u32) {
        if !self.native_scalars.is_empty() {
            self.detach_native_scalar(abs_index);
        }
        let idx = abs_index as usize;
        debug_assert!(
            self.is_live_slot(abs_index),
            "Generation index {} out of bounds",
            abs_index
        );

        step_slots(
            &mut self.slot_generations[idx..=idx],
            &mut self.slot_epochs[idx..=idx],
            &mut self.global_epoch,
        );
    }

    /// Gets the CBGR epoch for a register slot by absolute index.
    ///
    /// Used when creating Tier 0 references: the epoch at creation time
    /// is embedded in the reference value for wraparound protection.
    #[inline(always)]
    pub fn get_epoch(&self, abs_index: u32) -> u16 {
        let idx = abs_index as usize;
        debug_assert!(self.is_live_slot(abs_index), "Epoch index {} out of bounds", abs_index);
        self.slot_epochs[idx]
    }

    /// Gets both generation and epoch for a register slot atomically.
    ///
    /// This is the preferred method for reference creation as it ensures
    /// consistent generation/epoch pairs.
    #[inline(always)]
    pub fn get_generation_epoch(&self, abs_index: u32) -> (u32, u16) {
        let idx = abs_index as usize;
        debug_assert!(
            self.is_live_slot(abs_index),
            "Generation/epoch index {} out of bounds",
            abs_index
        );
        (self.slot_generations[idx], self.slot_epochs[idx])
    }

    /// Validates a reference's generation and epoch against current values.
    ///
    /// Returns true if the reference is still valid (generation and epoch match).
    #[inline(always)]
    pub fn validate_ref(&self, abs_index: u32, ref_gen: u32, ref_epoch: u16) -> bool {
        // Special sentinel for Tier 1/2 references (skip validation)
        if ref_gen == GEN_NO_CHECK {
            return true;
        }

        let idx = abs_index as usize;
        if !self.is_live_slot(abs_index) {
            return false;
        }

        self.slot_generations[idx] == ref_gen && self.slot_epochs[idx] == ref_epoch
    }

    /// Returns the global epoch counter.
    pub fn global_epoch(&self) -> u64 {
        self.global_epoch
    }

    /// Returns the current top offset.
    pub fn top(&self) -> usize {
        self.top
    }

    /// Returns the total capacity.
    pub fn capacity(&self) -> usize {
        self.registers.len()
    }

    /// Clears all registers (resets top to 0).
    pub fn clear(&mut self) {
        self.pop_frame(0);
        if !self.native_scalars.is_empty() {
            let retired: verum_common::List<usize> = self
                .native_scalars
                .values()
                .map(|cell| cell.address() as usize)
                .collect();
            self.native_scalars.clear();
            for addr in retired {
                self.retire_scalar_address(addr);
            }
        }
        self.pages = None;
        self.direct_access = false;
    }

    /// Copies registers from one range to another.
    ///
    /// Used for argument passing during function calls.
    pub fn copy_range(
        &mut self,
        src_base: u32,
        src_start: Reg,
        dst_base: u32,
        dst_start: Reg,
        count: u16,
    ) {
        for i in 0..count {
            let src_idx = (src_base + src_start.0 as u32 + i as u32) as usize;
            let dst_idx = (dst_base + dst_start.0 as u32 + i as u32) as usize;
            debug_assert!(src_idx < self.top && dst_idx < self.top);
            let src_slot = self.physical_slot(src_idx as u32) as usize;
            let dst_slot = self.physical_slot(dst_idx as u32) as usize;
            let value = self.get_absolute(src_slot as u32);
            self.set_absolute(dst_slot as u32, value);
        }
    }

    /// Swaps two registers.
    #[inline]
    pub fn swap(&mut self, base: u32, r1: Reg, r2: Reg) {
        let idx1 = (base + r1.0 as u32) as usize;
        let idx2 = (base + r2.0 as u32) as usize;
        debug_assert!(idx1 < self.top && idx2 < self.top);
        let first = self.physical_slot(idx1 as u32) as usize;
        let second = self.physical_slot(idx2 as u32) as usize;
        if self.native_scalars.is_empty() {
            self.registers.swap(first, second);
        } else {
            let a = self.get_absolute(first as u32);
            let b = self.get_absolute(second as u32);
            self.set_absolute(first as u32, b);
            self.set_absolute(second as u32, a);
        }
    }

    /// Returns an iterator over registers in a frame.
    pub fn frame_iter(&self, base: u32, count: u16) -> impl Iterator<Item = Value> + '_ {
        let start = base as usize;
        let end = (start + count as usize).min(self.top);
        (start..end).map(|logical| self.get_absolute(self.physical_slot(logical as u32)))
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/observer_generation_seed.rs"]
mod observer_generation_seed;

#[cfg(test)]
#[path = "../../tests/unit/register_native_scalars.rs"]
mod native_scalar_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_register_file_creation() {
        let rf = RegisterFile::new();
        assert_eq!(rf.top(), 0);
        assert!(rf.capacity() >= INITIAL_CAPACITY);
    }

    #[test]
    fn test_push_pop_frame() {
        let mut rf = RegisterFile::new();

        // Push first frame
        let base1 = rf.push_frame(10);
        assert_eq!(base1, 0);
        assert_eq!(rf.top(), 10);

        // Push second frame
        let base2 = rf.push_frame(20);
        assert_eq!(base2, 10);
        assert_eq!(rf.top(), 30);

        // Pop second frame
        rf.pop_frame(base2);
        assert_eq!(rf.top(), 10);

        // Pop first frame
        rf.pop_frame(base1);
        assert_eq!(rf.top(), 0);
    }

    #[test]
    fn test_get_set() {
        let mut rf = RegisterFile::new();
        let base = rf.push_frame(16);

        // Set and get
        rf.set(base, Reg(0), Value::from_i64(42));
        rf.set(base, Reg(5), Value::from_bool(true));
        rf.set(base, Reg(15), Value::from_f64(3.14));

        assert_eq!(rf.get(base, Reg(0)).as_i64(), 42);
        assert!(rf.get(base, Reg(5)).as_bool());
        assert_eq!(rf.get(base, Reg(15)).as_f64(), 3.14);

        // Unset registers should be unit
        assert!(rf.get(base, Reg(1)).is_unit());
    }

    #[test]
    fn test_copy_range() {
        let mut rf = RegisterFile::new();
        let base1 = rf.push_frame(10);
        let base2 = rf.push_frame(10);

        // Set up source
        rf.set(base1, Reg(0), Value::from_i64(1));
        rf.set(base1, Reg(1), Value::from_i64(2));
        rf.set(base1, Reg(2), Value::from_i64(3));

        // Copy to destination
        rf.copy_range(base1, Reg(0), base2, Reg(5), 3);

        // Verify
        assert_eq!(rf.get(base2, Reg(5)).as_i64(), 1);
        assert_eq!(rf.get(base2, Reg(6)).as_i64(), 2);
        assert_eq!(rf.get(base2, Reg(7)).as_i64(), 3);
    }

    #[test]
    fn test_swap() {
        let mut rf = RegisterFile::new();
        let base = rf.push_frame(4);

        rf.set(base, Reg(0), Value::from_i64(10));
        rf.set(base, Reg(1), Value::from_i64(20));

        rf.swap(base, Reg(0), Reg(1));

        assert_eq!(rf.get(base, Reg(0)).as_i64(), 20);
        assert_eq!(rf.get(base, Reg(1)).as_i64(), 10);
    }

    #[test]
    fn test_frame_iter() {
        let mut rf = RegisterFile::new();
        let base = rf.push_frame(5);

        for i in 0..5 {
            rf.set(base, Reg(i), Value::from_i64(i as i64));
        }

        let values: Vec<_> = rf.frame_iter(base, 5).collect();
        assert_eq!(values.len(), 5);
        for (i, v) in values.iter().enumerate() {
            assert_eq!(v.as_i64(), i as i64);
        }
    }

    #[test]
    fn test_clear() {
        let mut rf = RegisterFile::new();
        rf.push_frame(100);
        assert_eq!(rf.top(), 100);

        rf.clear();
        assert_eq!(rf.top(), 0);
    }

    #[test]
    fn test_multiple_frames() {
        let mut rf = RegisterFile::new();

        // Simulate a call stack
        let bases: Vec<u32> = (0..100).map(|_| rf.push_frame(16)).collect();

        assert_eq!(rf.top(), 1600);

        // Set a value in each frame
        for (i, &base) in bases.iter().enumerate() {
            rf.set(base, Reg(0), Value::from_i64(i as i64));
        }

        // Verify values are separate
        for (i, &base) in bases.iter().enumerate() {
            assert_eq!(rf.get(base, Reg(0)).as_i64(), i as i64);
        }
    }

    #[test]
    fn test_growth() {
        let mut rf = RegisterFile::with_capacity(16);
        assert_eq!(rf.capacity(), 16);

        // Force growth
        let base = rf.push_frame(100);
        assert!(rf.capacity() >= 100);
        assert_eq!(rf.top(), 100);

        // Access should work
        rf.set(base, Reg(99), Value::from_i64(99));
        assert_eq!(rf.get(base, Reg(99)).as_i64(), 99);
    }

    #[test]
    fn test_unsafe_access() {
        let mut rf = RegisterFile::new();
        let base = rf.push_frame(16);

        rf.set(base, Reg(5), Value::from_i64(123));

        unsafe {
            assert_eq!(rf.get_unchecked(base, Reg(5)).as_i64(), 123);

            rf.set_unchecked(base, Reg(5), Value::from_i64(456));
            assert_eq!(rf.get_unchecked(base, Reg(5)).as_i64(), 456);
        }
    }
}

impl RegisterFile {
    // Reserve virtual scalar lifetimes overlapping the still live producer.
    // Allow one pop and at most one private typed retirement in that producer.
    pub(super) fn after_producer(&self, base: u32, delta: &[u16]) -> bool {
        let first = base as usize;
        let end = (first + delta.len()).max(self.top);
        self.direct_access()
            && first <= self.top
            && end <= self.registers.len().min(MAX_SIZE)
            && self.slot_generations[first..end]
                .iter()
                .enumerate()
                .all(|(i, &g)| {
                    g <= GEN_MAX - 2 - u32::from(delta.get(i).copied().unwrap_or_default())
                })
    }
}
