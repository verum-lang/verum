//! Reference Aliasing Detection System
//!
//! Reference safety invariants: managed refs validated at dereference, checked refs proven safe at compile time, unsafe refs unchecked
//!
//! This module implements compile-time verification of Verum's borrowing rules:
//! - At most one mutable reference to a value at any time
//! - Multiple immutable references allowed if no mutable references exist
//! - References cannot outlive their referents
//! - Field-level aliasing detection for partial borrows
//!
//! # Borrow Rules
//!
//! ```verum
//! let mut x = 42;
//! let r1 = &x; // OK: first immutable borrow
//! let r2 = &x; // OK: multiple immutable borrows allowed
//! // let r3 = &mut x; // ERROR: mutable borrow while immutable borrows active
//! println("{}, {}", r1, r2); // Use borrows
//! let r3 = &mut x; // OK: now allowed, r1 and r2 no longer used
//! ```
//!
//! # Field-Level Borrowing
//!
//! ```verum
//! type Point is { x: Int, y: Int };
//! let mut p = Point { x: 1, y: 2 };
//! let rx = &mut p.x; // Borrow field x
//! let ry = &mut p.y; // OK: different fields, no conflict
//! // let rp = &mut p; // ERROR: conflicts with field borrows
//! ```

use crate::TypeError;
use std::sync::atomic::{AtomicU64, Ordering};
use verum_ast::span::Span;
use verum_common::{List, Map, Maybe, Set, Text};

/// Global counter for unique reference IDs
static REF_ID_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Unique identifier for a reference
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RefId(u64);

impl RefId {
    /// Generate a new unique reference ID
    pub fn new() -> Self {
        Self(REF_ID_COUNTER.fetch_add(1, Ordering::Relaxed))
    }
}

impl Default for RefId {
    fn default() -> Self {
        Self::new()
    }
}

/// Field and constant-index labels contain no dots. A whole place overlaps
/// every projection, and a projected write overlaps its ancestors and descendants.
fn projections_overlap(left: Option<&str>, right: Option<&str>) -> bool {
    left.zip(right).is_none_or(|(left, right)| {
        left.split('.').zip(right.split('.')).all(|(left, right)| left == right)
    })
}

/// Represents an active borrow
#[derive(Debug, Clone)]
pub struct Borrow {
    /// Unique identifier for this borrow
    pub id: RefId,
    /// The variable being borrowed
    pub target: Text,
    /// The local slot remains fixed across writes and branch joins. Callers
    /// without binding evidence must still conflict with every matching name.
    binding: Maybe<u64>,
    /// Field path if borrowing a field (e.g., "x" for point.x)
    pub field_path: Option<Text>,
    /// Whether this is a mutable borrow
    pub is_mutable: bool,
    /// Where the borrow was created
    pub span: Span,
    /// Scope depth where this borrow was created
    pub scope_depth: usize,
}

impl Borrow {
    fn overlaps_binding(&self, binding: Maybe<u64>) -> bool {
        self.binding.zip(binding).is_none_or(|(left, right)| left == right)
    }
}

// ==================== Closure Capture Tracking ====================
// Memory layout and reference representation: ThinRef (16 bytes) for sized types, FatRef (24 bytes) for unsized types — .5 - Closure captures

/// How a variable is captured by a closure
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CaptureMode {
    /// Variable is moved into the closure (ownership transferred)
    /// Used for: move closures, consumed values
    Move,
    /// Variable is borrowed immutably (&T)
    /// Used for: read-only access in Fn closures
    Borrow,
    /// Variable is borrowed mutably (&mut T)
    /// Used for: mutable access in FnMut closures
    MutBorrow,
}

/// Represents a capture by a closure
#[derive(Debug, Clone)]
pub struct Capture {
    /// The variable being captured
    pub target: Text,
    /// Field path if capturing a field (e.g., "x" for point.x)
    pub field_path: Option<Text>,
    /// How the variable is captured
    pub mode: CaptureMode,
    /// Where the capture occurs (closure definition)
    pub span: Span,
}

/// Closure capture set - all variables captured by a closure
#[derive(Debug, Clone, Default)]
pub struct CaptureSet {
    /// All captures in this closure
    pub captures: List<Capture>,
    /// Whether this is a move closure (captures by value by default)
    pub is_move: bool,
}

impl CaptureSet {
    pub fn new(is_move: bool) -> Self {
        Self {
            captures: List::new(),
            is_move,
        }
    }

    /// Add a capture to the set
    pub fn add(&mut self, capture: Capture) {
        // Check if already captured - upgrade mode if needed
        for existing in self.captures.iter_mut() {
            if existing.target == capture.target && existing.field_path == capture.field_path {
                // Upgrade: Borrow -> MutBorrow, anything -> Move
                match (existing.mode, capture.mode) {
                    (CaptureMode::Borrow, CaptureMode::MutBorrow) => {
                        existing.mode = CaptureMode::MutBorrow;
                    }
                    (_, CaptureMode::Move) => {
                        existing.mode = CaptureMode::Move;
                    }
                    _ => {}
                }
                return;
            }
        }
        self.captures.push(capture);
    }

    /// Check if a variable is captured
    pub fn captures_var(&self, var: &str) -> bool {
        self.captures.iter().any(|c| c.target.as_str() == var)
    }

    /// Get the capture mode for a variable
    pub fn capture_mode(&self, var: &str) -> Option<CaptureMode> {
        self.captures
            .iter()
            .find(|c| c.target.as_str() == var)
            .map(|c| c.mode)
    }
}

// ==================== Iterator Invalidation Tracking ====================
// CBGR checking: generation counter validation at each dereference, epoch-based tracking prevents wraparound — .2 - Iterator safety

/// Tracks an active iterator and what it borrows
#[derive(Debug, Clone)]
pub struct ActiveIterator {
    /// Unique ID for this iterator
    pub id: RefId,
    /// Variable holding the iterator
    pub iter_var: Text,
    /// The collection being iterated over
    pub collection: Text,
    /// Whether the iterator borrows mutably
    pub is_mutable: bool,
    /// Where the iterator was created
    pub span: Span,
}

// ==================== Async Borrow Tracking ====================
// Context checking: verifying all required contexts are provided at call sites — Async lifetime bounds

/// Tracks borrows that cross async boundaries
#[derive(Debug, Clone)]
pub struct AsyncBorrow {
    /// The underlying borrow
    pub borrow: Borrow,
    /// Whether this borrow crosses an await point
    pub crosses_await: bool,
    /// The async scope depth where this borrow exists
    pub async_scope: usize,
}

/// Tracks active borrows and detects aliasing conflicts
#[derive(Debug, Clone)]
pub struct BorrowTracker {
    /// Active mutable borrows: target -> Borrow
    active_mut_borrows: Map<Text, List<Borrow>>,

    /// Active immutable borrows: target -> List<Borrow>
    active_immut_borrows: Map<Text, List<Borrow>>,

    /// Field-level borrows: "var.field" -> Borrow
    /// Tracks when specific fields are borrowed
    field_borrows: Map<Text, Borrow>,

    /// Current scope depth
    scope_depth: usize,

    /// Stack of scope boundaries (scope_depth at entry)
    scope_stack: List<usize>,

    /// All borrows created in current scope (for cleanup on scope exit)
    borrows_by_scope: Map<usize, List<RefId>>,

    /// Reference ID to borrow mapping for lookups
    ref_to_borrow: Map<RefId, Borrow>,

    /// Variables that have been reborrowed (allows &mut from &mut)
    reborrowed_from: Map<Text, Text>,

    /// NLL: Every possible loan carried by a holder, including branch results.
    /// When `let x = &foo.bar`, tracks that `x` holds a reference to `foo.bar`
    ref_holders: Map<Text, List<RefId>>,

    /// NLL: Maps RefId to its holder variable name (reverse lookup)
    ref_id_to_holder: Map<RefId, Text>,

    // ==================== Closure Capture Tracking ====================
    /// Active closure captures: closure_id -> CaptureSet
    /// Tracks what each closure in the current scope captures
    closure_captures: Map<RefId, CaptureSet>,

    /// Variables currently captured by active closures
    /// Maps variable -> list of (closure_id, capture_mode)
    captured_by: Map<Text, List<(RefId, CaptureMode)>>,

    // ==================== Iterator Tracking ====================
    /// Active iterators: iter_var -> ActiveIterator
    active_iterators: Map<Text, ActiveIterator>,

    /// Collections currently being iterated: collection -> iterator_id
    iterated_collections: Map<Text, RefId>,

    // ==================== Async Tracking ====================
    /// Current async scope depth (0 = not in async)
    async_scope_depth: usize,

    /// Borrows that need to be Send for async
    async_borrows: List<AsyncBorrow>,

    /// Whether we're currently inside an await expression
    in_await: bool,

    // ==================== Two-Phase Borrow Tracking ====================
    // Memory layout and reference representation: ThinRef (16 bytes) for sized types, FatRef (24 bytes) for unsized types — .6 - Two-phase borrows
    /// Variables with pending two-phase borrows.
    /// During argument evaluation, these allow additional immutable borrows.
    /// When the method call actually executes, they become full mutable borrows.
    two_phase_borrows: Set<Text>,

    // ==================== NLL Last Borrow Tracking ====================
    // Spec: L0-critical/reference_system/access_rules/ref_scope_valid
    /// Loans produced by the current expression, awaiting a let-bound holder.
    /// A control-flow join may carry several mutually exclusive origins.
    last_borrow: List<RefId>,

    // ==================== Current Closure Context ====================
    // Spec: L0-critical/reference_system/access_rules/ref_closure_capture
    /// Stack of closure IDs we're currently inside.
    /// Used to distinguish between code inside vs outside a closure.
    closure_scope_stack: List<RefId>,
}

impl BorrowTracker {
    /// Create a new borrow tracker
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Self {
            active_mut_borrows: Map::new(),
            active_immut_borrows: Map::new(),
            field_borrows: Map::new(),
            scope_depth: 0,
            scope_stack: List::new(),
            borrows_by_scope: Map::new(),
            ref_to_borrow: Map::new(),
            reborrowed_from: Map::new(),
            ref_holders: Map::new(),
            ref_id_to_holder: Map::new(),
            // Closure tracking
            closure_captures: Map::new(),
            captured_by: Map::new(),
            // Iterator tracking
            active_iterators: Map::new(),
            iterated_collections: Map::new(),
            // Async tracking
            async_scope_depth: 0,
            async_borrows: List::new(),
            in_await: false,
            // Two-phase borrow tracking
            two_phase_borrows: Set::new(),
            // NLL last borrow tracking
            last_borrow: List::new(),
            // Closure scope tracking
            closure_scope_stack: List::new(),
        }
    }

    /// Create a new scope-local tracker (for entering functions)
    pub fn new_scope(&self) -> Self {
        Self::new()
    }

    /// Enter a new scope
    pub fn enter_scope(&mut self) {
        self.scope_stack.push(self.scope_depth);
        self.scope_depth += 1;
    }

    pub(crate) fn scope_depth(&self) -> usize {
        self.scope_depth
    }

    /// A direct address in a literal already has an exclusive loan. Only the
    /// original acquisition, in this region, can establish the transfer.
    /// Overlap alone is insufficient, as is a loan held by another binding.
    pub(crate) fn fresh_exclusive_loan(
        &self,
        root: &Text,
        binding: Maybe<u64>,
        field: Maybe<&str>,
        site: Span,
    ) -> Maybe<RefId> {
        let loan = self.overlapping_borrow(root, binding, field, false)?;
        (!site.is_empty() && loan.span == site && loan.scope_depth == self.scope_depth
            && loan.target == *root && loan.binding == binding && loan.field_path.as_deref() == field
            && self.is_unheld_exclusive_loan(loan.id)).then_some(loan.id)
    }

    /// Remove only the old holder. The active loan, acquisition site,
    /// projection and lexical region survive the ownership transfer.
    pub(crate) fn take_held_exclusive_loan(
        &mut self, holder: &str, target: &Text, slot: u64, field: Maybe<&str>,
    ) -> Maybe<RefId> {
        let id = {
            let mut matches = self.get_held_borrows(holder).filter(|loan| {
                loan.is_mutable && loan.scope_depth <= self.scope_depth
                    && loan.target == *target && loan.binding == Some(slot)
                    && loan.field_path.as_deref() == field
                    && self.ref_id_to_holder.get(&loan.id).is_some_and(|name| name.as_str() == holder)
            });
            let id = matches.next()?.id;
            if matches.next().is_some() { return None; }
            id
        };
        self.detach_holder(id);
        Some(id)
    }

    pub(crate) fn is_unheld_exclusive_loan(&self, id: RefId) -> bool {
        self.unheld_exclusive_site(id).is_some()
    }

    pub(crate) fn unheld_exclusive_site(&self, id: RefId) -> Maybe<Span> {
        self.ref_to_borrow.get(&id).filter(|loan| {
            loan.is_mutable && loan.scope_depth <= self.scope_depth
                && !self.ref_id_to_holder.contains_key(&id)
        }).map(|loan| loan.span)
    }

    /// Loans created by this expression in its current evaluation region.
    pub(crate) fn expression_loans(&self, expression: Span) -> List<RefId> {
        self.borrows_by_scope.get(&self.scope_depth).into_iter().flatten()
            .copied().filter(|id| self.ref_to_borrow.get(id).is_some_and(|loan|
                loan.span == expression && loan.scope_depth == self.scope_depth))
            .collect()
    }

    /// A selected pattern may finish observing its subject. A guard that
    /// stored a loan into an outer place has already extended its region.
    pub(crate) fn end_unheld_loans(&mut self, ids: &[RefId], region: usize) {
        for id in ids {
            if !self.ref_id_to_holder.contains_key(id)
                && self.ref_to_borrow.get(id).is_some_and(|loan| loan.scope_depth == region)
            {
                self.release_borrow_by_id(*id);
            }
        }
    }

    /// Storing a reference in an outer place transfers its live loans to that
    /// place's region. Preserve loan identity and access mode, including mutable
    /// loans; a scope boundary cannot turn an exclusive loan into a shared one.
    pub(crate) fn retain_place_loans(&mut self, target: &Text, binding: u64, field: Option<&str>, region: usize) -> bool {
        let loans: List<_> = self.ref_to_borrow.values().filter(|loan| {
            loan.target == *target && loan.binding == Some(binding) && match (loan.field_path.as_deref(), field) {
                (Some(a), Some(b)) => a == b || a.strip_prefix(b).is_some_and(|s| s.starts_with('.'))
                    || b.strip_prefix(a).is_some_and(|s| s.starts_with('.')),
                _ => true,
            }
        }).cloned().collect();
        let found = !loans.is_empty();
        for mut loan in loans {
            if loan.scope_depth > region {
                self.release_borrow_by_id(loan.id);
                loan.scope_depth = region;
                self.restore_live_loan(loan);
            }
        }
        found
    }

    /// Exit the current scope, releasing all borrows created in it
    pub fn exit_scope(&mut self) {
        if let Some(parent_depth) = self.scope_stack.pop() {
            // Remove all borrows created at current scope depth
            if let Some(borrow_ids) = self.borrows_by_scope.remove(&self.scope_depth) {
                for ref_id in borrow_ids.iter() {
                    self.release_borrow_by_id(*ref_id);
                }
            }
            self.scope_depth = parent_depth;
        }
    }

    /// A reference-bearing result transfers the region's loans to its caller.
    /// Keep their identities and access modes; ending a pattern scope does not
    /// make a still-reachable reference cease to borrow its source.
    pub(crate) fn exit_scope_retaining_loans(&mut self) {
        let Some(parent) = self.scope_stack.pop() else {
            return;
        };
        let loans: List<_> = self
            .borrows_by_scope
            .remove(&self.scope_depth)
            .into_iter()
            .flatten()
            .filter_map(|id| self.ref_to_borrow.get(&id).cloned())
            .collect();
        let mut last = self.last_borrow.clone();
        self.scope_depth = parent;
        for mut loan in loans {
            if !last.contains(&loan.id) {
                last.push(loan.id);
            }
            self.release_borrow_by_id(loan.id);
            loan.scope_depth = parent;
            self.restore_live_loan(loan);
        }
        last.retain(|id| self.ref_to_borrow.contains_key(id));
        self.last_borrow = last;
    }

    /// Alternative branches do not execute together. Their possible escaping
    /// loans constrain the continuation by union, never by intersection.
    pub(crate) fn merge_live_loans(&mut self, alternative: &Self) {
        let mut pending = self.last_borrow.clone();
        for id in &alternative.last_borrow {
            if !pending.contains(id) {
                pending.push(*id);
            }
        }
        for loan in alternative.ref_to_borrow.values() {
            if self.ref_to_borrow.get(&loan.id).is_none_or(|current| loan.scope_depth < current.scope_depth) {
                self.release_borrow_by_id(loan.id);
                self.restore_live_loan(loan.clone());
            }
        }
        self.last_borrow = pending;
    }

    fn restore_live_loan(&mut self, loan: Borrow) {
        if let Some(field) = &loan.field_path {
            self.register_field_borrow(format!("{}.{}", loan.target, field).into(), loan);
        } else {
            self.register_borrow(loan);
        }
    }

    pub(crate) fn has_current_loans(&self) -> bool {
        !self.ref_to_borrow.is_empty()
            && self.borrows_by_scope.get(&self.scope_depth).is_some_and(|ids| !ids.is_empty())
    }

    pub(crate) fn has_live_loans(&self) -> bool {
        !self.ref_to_borrow.is_empty()
    }

    /// Check the same lexical storage and projection used by temporary
    /// arguments and writes, then record the loan in its evaluation region.
    pub(crate) fn borrow_place(
        &mut self, target: Text, binding: Maybe<u64>, field: Maybe<&str>,
        mutable: bool, span: Span,
    ) -> Result<RefId, TypeError> {
        if let Some(error) = self.check_place_borrow(&target, binding, field, mutable, span) {
            return Err(error);
        }
        Ok(self.activate_place_loan(target, binding, field.map(Text::from), mutable, span))
    }

    fn activate_place_loan(
        &mut self, target: Text, binding: Maybe<u64>, field_path: Maybe<Text>,
        is_mutable: bool, span: Span,
    ) -> RefId {
        let id = RefId::new();
        let loan = Borrow {
            id, target, binding, field_path, is_mutable, span, scope_depth: self.scope_depth,
        };
        if loan.field_path.is_none() {
            self.last_borrow = List::from_single(id);
        }
        self.restore_live_loan(loan);
        id
    }

    /// Create an immutable borrow of a variable
    pub fn borrow_immut(
        &mut self,
        target: impl Into<Text>,
        span: Span,
    ) -> Result<RefId, TypeError> {
        let target = target.into();

        // Check: no active mutable borrows of this target
        if let Some(mut_borrows) = self.active_mut_borrows.get(&target) {
            if let Some(existing) = mut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: existing.span,
                    existing_is_mut: true,
                    new_borrow_span: span,
                    new_is_mut: false,
                });
            }
        }

        // Create the immutable borrow
        Ok(self.activate_place_loan(target, None, None, false, span))
    }

    /// Create a mutable borrow of a variable
    pub fn borrow_mut(&mut self, target: impl Into<Text>, span: Span) -> Result<RefId, TypeError> {
        let target = target.into();

        // NOTE: Do NOT release expired borrows here. Standalone `&mut x` creation
        // must conflict with active immutable borrows of `x`. Only method calls
        // (via `borrow_mut_for_call`) release prior borrows at the call boundary,
        // because method calls are natural NLL release points (the borrow ends
        // at its last use, which is the prior method return).
        //

        // Example that must still error:
        //  let r1 = &data; // immutable borrow active
        //  let r2 = &mut data; // ERROR: cannot borrow mutably while r1 is active
        //

        // Example that should work (handled by borrow_mut_for_call):
        //  let len = data.len(); // immutable borrow released after call returns
        //  data.push(1); // OK: no active immutable borrows

        // Check: no active mutable borrows of this target
        if let Some(mut_borrows) = self.active_mut_borrows.get(&target) {
            if let Some(existing) = mut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: existing.span,
                    existing_is_mut: true,
                    new_borrow_span: span,
                    new_is_mut: true,
                });
            }
        }

        // Check: no active immutable borrows of this target
        if let Some(immut_borrows) = self.active_immut_borrows.get(&target) {
            if let Some(existing) = immut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: existing.span,
                    existing_is_mut: false,
                    new_borrow_span: span,
                    new_is_mut: true,
                });
            }
        }

        // Check: no active field borrows of this target (e.g., &container.value
        // conflicts with &mut container — borrowing a field means parent is borrowed)
        let target_prefix = format!("{}.", target);
        for (field_key, field_borrow) in self.field_borrows.iter() {
            if field_key.starts_with(&target_prefix) {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: field_borrow.span,
                    existing_is_mut: field_borrow.is_mutable,
                    new_borrow_span: span,
                    new_is_mut: true,
                });
            }
        }

        // Create the mutable borrow
        Ok(self.activate_place_loan(target, None, None, true, span))
    }

    /// Create an *immutable* borrow for a function call argument (NLL behavior).
    ///
    /// Analogue of `borrow_mut_for_call` for the common `call(&value)` pattern.
    /// The returned borrow is NOT persisted in the tracker — a function call
    /// argument is live only for the duration of the call itself, and the
    /// callee cannot leak the reference into any enclosing binding unless
    /// the return type explicitly contains a reference (that case is handled
    /// elsewhere by `link_holder_to_last_borrow`).
    ///
    /// Root fix for Issue #4 (NLL liveness over-retain): before this
    /// existed, `borrow_immut` was the only entry point and it always
    /// created a tracked, scope-lifetime borrow. A sequence like
    ///
    /// ```verum
    /// let sz = call(&value); // `&value` tracked past the call return
    /// mutate(&mut value); // ERROR: "previous immutable borrow"
    /// ```
    ///
    /// reported a false conflict because the immutable borrow was still
    /// "active" at the `&mut value` site even though it had no live holder.
    /// This function fixes the asymmetry with `borrow_mut_for_call`.
    pub fn borrow_immut_for_call(
        &mut self,
        target: impl Into<Text>,
        span: Span,
    ) -> Result<RefId, TypeError> {
        let target = target.into();

        // An immutable call-arg read is compatible with existing immutable
        // borrows (multiple readers are fine). Still reject if a *mutable*
        // borrow is outstanding — the mutable side must be sole-owner by
        // contract.
        if let Some(mut_borrows) = self.active_mut_borrows.get(&target)
            && let Some(existing) = mut_borrows.first()
        {
            return Err(TypeError::BorrowConflict {
                var: target,
                existing_borrow_span: existing.span,
                existing_is_mut: true,
                new_borrow_span: span,
                new_is_mut: false,
            });
        }

        // Do NOT register the borrow: it has no persistent holder and will
        // not outlive the call. Returning a fresh RefId keeps the infer.rs
        // call sites uniform with `borrow_mut_for_call`.
        Ok(RefId::new())
    }

    /// Create a mutable borrow for a function call argument (NLL behavior).
    /// Unlike `borrow_mut`, this releases field borrows first to simulate NLL.
    /// This is used when passing `&mut whole_struct` to a function, where
    /// field borrows should end at the call site.
    pub fn borrow_mut_for_call(
        &mut self,
        target: impl Into<Text>,
        span: Span,
    ) -> Result<RefId, TypeError> {
        let target = target.into();

        // NLL: Release field borrows before checking - they end at function call
        self.release_field_borrows_for_call(&target);

        // NOTE: Do NOT call nll_release_expired_borrows_for here.
        // That function assumes all held borrows are expired, but for function call
        // arguments like `modify_data(&mut numbers)`, borrows held by named variables
        // (e.g., `let sum_ref = &numbers`) may still be live after the call.
        // The unheld-borrow release logic below handles NLL correctly.

        // NLL: Release only UNHELD immutable borrows of the target for method calls.
        // When a mutable method call like `data.push(1)` occurs, prior immutable
        // borrows from earlier statements (e.g., `data.len()`) that are NOT stored
        // in a named variable are no longer live — the method call boundary is a
        // natural NLL release point.
        //

        // However, borrows held by named variables (e.g., `let sum_ref = &numbers`)
        // are still live and MUST NOT be released — they conflict with the mutable
        // borrow attempt. This prevents the aliasing violation in patterns like:
        //  let sum_ref = &numbers; // immutable borrow stored in variable
        //  modify_data(&mut numbers); // ERROR: conflicts with sum_ref
        //  read_data(sum_ref); // sum_ref is still used
        if let Some(immut_borrows) = self.active_immut_borrows.remove(&target) {
            let mut kept_borrows = List::new();
            for borrow in immut_borrows.iter() {
                // Check if this borrow is held by a named variable
                let is_held = self.ref_id_to_holder.contains_key(&borrow.id);
                if is_held {
                    // Keep the borrow — it's still live via a holder variable
                    kept_borrows.push(borrow.clone());
                } else {
                    // Release the unheld borrow
                    self.ref_to_borrow.remove(&borrow.id);
                    for (_, borrow_list) in self.borrows_by_scope.iter_mut() {
                        borrow_list.retain(|id| *id != borrow.id);
                    }
                }
            }
            if !kept_borrows.is_empty() {
                self.active_immut_borrows
                    .insert(target.clone(), kept_borrows);
            }
        }

        // Check: no active mutable borrows of this target
        if let Some(mut_borrows) = self.active_mut_borrows.get(&target) {
            if let Some(existing) = mut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: existing.span,
                    existing_is_mut: true,
                    new_borrow_span: span,
                    new_is_mut: true,
                });
            }
        }

        // The whole-value argument overlaps every retained field loan too.
        if let Some(error) = self.check_place_borrow(&target, None, None, true, span) {
            return Err(error);
        }

        // Create the temporary mutable borrow (not tracked - it's only for the call)
        // For function calls, we don't need to track the borrow since it ends immediately
        Ok(RefId::new())
    }

    /// Create an immutable borrow of a field
    pub fn borrow_field_immut(
        &mut self,
        target: impl Into<Text>,
        field: impl Into<Text>,
        span: Span,
    ) -> Result<RefId, TypeError> {
        let target = target.into();
        let field = field.into();
        let field_key = format!("{}.{}", target, field);

        // Check: no mutable borrow of the whole struct
        if let Some(mut_borrows) = self.active_mut_borrows.get(&target) {
            if let Some(existing) = mut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: existing.span,
                    existing_is_mut: true,
                    new_borrow_span: span,
                    new_is_mut: false,
                });
            }
        }

        // Check: no mutable borrow of this specific field
        if let Some(existing) = self.field_borrows.get(&Text::from(field_key.as_str())) {
            if existing.is_mutable {
                return Err(TypeError::FieldBorrowConflict {
                    var: target,
                    field: field.clone(),
                    existing_span: existing.span,
                    new_span: span,
                });
            }
        }

        Ok(self.activate_place_loan(target, None, Some(field), false, span))
    }

    /// Create an *immutable* FIELD/ELEMENT borrow for a call argument
    /// (NLL behavior) — the field twin of [`Self::borrow_immut_for_call`].
    ///
    /// `f(&x.field)` / `recv.method(&xs[i])` take a borrow that is live
    /// only for the duration of the call; the callee cannot leak it
    /// without a reference-carrying return type (handled elsewhere by
    /// `link_holder_to_last_borrow`). Registering it persistently makes
    /// it linger for the rest of the lexical scope and phantom-conflict
    /// with a later mutation (NLL-ARG-BORROW-1 second leg — live
    /// failure: `words[j].cmp(&words[i])` then `words[i] = t` reported
    /// E310 with no live holder anywhere).
    ///
    /// Same conflict checks as `borrow_field_immut` (a *mutable*
    /// outstanding borrow of the whole target or the same field is a
    /// real conflict), NO registration.
    pub fn borrow_field_immut_for_call(
        &mut self,
        target: impl Into<Text>,
        field: impl Into<Text>,
        span: Span,
    ) -> Result<RefId, TypeError> {
        let target = target.into();
        let field = field.into();
        let field_key = format!("{}.{}", target, field);

        if let Some(mut_borrows) = self.active_mut_borrows.get(&target) {
            if let Some(existing) = mut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: existing.span,
                    existing_is_mut: true,
                    new_borrow_span: span,
                    new_is_mut: false,
                });
            }
        }
        if let Some(existing) = self.field_borrows.get(&Text::from(field_key.as_str())) {
            if existing.is_mutable {
                return Err(TypeError::FieldBorrowConflict {
                    var: target,
                    field,
                    existing_span: existing.span,
                    new_span: span,
                });
            }
        }
        Ok(RefId::new())
    }

    /// Create a mutable borrow of a field
    pub fn borrow_field_mut(
        &mut self,
        target: impl Into<Text>,
        field: impl Into<Text>,
        span: Span,
    ) -> Result<RefId, TypeError> {
        let target = target.into();
        let field = field.into();
        let field_key = format!("{}.{}", target, field);

        // Check: no mutable borrow of the whole struct
        if let Some(mut_borrows) = self.active_mut_borrows.get(&target) {
            if let Some(existing) = mut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: existing.span,
                    existing_is_mut: true,
                    new_borrow_span: span,
                    new_is_mut: true,
                });
            }
        }

        // Check: no immutable borrow of the whole struct
        if let Some(immut_borrows) = self.active_immut_borrows.get(&target) {
            if let Some(existing) = immut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: target,
                    existing_borrow_span: existing.span,
                    existing_is_mut: false,
                    new_borrow_span: span,
                    new_is_mut: true,
                });
            }
        }

        // Check: no existing borrow of this specific field
        if let Some(existing) = self.field_borrows.get(&Text::from(field_key.as_str())) {
            return Err(TypeError::FieldBorrowConflict {
                var: target,
                field: field.clone(),
                existing_span: existing.span,
                new_span: span,
            });
        }

        Ok(self.activate_place_loan(target, None, Some(field), true, span))
    }

    /// Release a borrow explicitly (when reference goes out of use)
    pub fn release_borrow(&mut self, ref_id: RefId) {
        self.release_borrow_by_id(ref_id);
    }

    /// Register that a variable holds a borrow.
    /// Called when `let x = &foo;` to track that `x` holds a reference.
    pub fn register_holder(&mut self, holder: impl Into<Text>, ref_id: RefId) {
        let holder = holder.into();
        let loans = self.ref_holders.entry(holder.clone()).or_default();
        if !loans.contains(&ref_id) {
            loans.push(ref_id);
        }
        self.ref_id_to_holder.insert(ref_id, holder);
    }

    /// NLL: Link a variable to the last created borrow.
    /// Called when `let x = &value;` is processed to track that `x` holds
    /// a reference to `value`. This enables `*x` to release the borrow.
    /// Spec: L0-critical/reference_system/access_rules/ref_scope_valid
    pub fn link_holder_to_last_borrow(&mut self, holder: impl Into<Text>) {
        let holder = holder.into();
        for ref_id in std::mem::take(&mut self.last_borrow) {
            if self.ref_to_borrow.contains_key(&ref_id) {
                self.register_holder(holder.clone(), ref_id);
            }
        }
    }

    /// NLL: Check if there is a last borrow that can be linked to a holder.
    pub fn has_last_borrow(&self) -> bool {
        !self.last_borrow.is_empty()
    }

    /// NLL: Clear the last borrow tracking (e.g., after processing non-reference let).
    pub fn clear_last_borrow(&mut self) {
        self.last_borrow.clear();
    }

    /// Mark a variable as being used (for NLL liveness tracking).
    /// Returns true if the variable holds a borrow.
    pub fn mark_variable_used(&mut self, var_name: &str) -> bool {
        self.ref_holders.contains_key(&Text::from(var_name))
    }

    /// NLL: Release a borrow when its holder variable is no longer used.
    /// This is the core NLL mechanism - borrows end at their last use point,
    /// not at the end of their lexical scope.
    ///
    /// Example:
    /// ```verum
    /// let mut data = 42;
    /// let r = &data; // Borrow starts
    /// println(*r); // Last use of r
    /// data = 100; // OK: borrow ended at last use of r
    /// ```
    pub fn release_borrow_at_last_use(&mut self, holder: &str) {
        // LoanEnds certifies a local holder in this block only. An inner
        // declaration can share its spelling with a still-live outer holder.
        let released: List<_> = self.get_held_borrows(holder)
            .filter(|loan| loan.scope_depth == self.scope_depth)
            .map(|loan| loan.id)
            .collect();
        for id in released {
            self.release_borrow_by_id(id);
        }
    }

    /// NLL: Check if a variable is currently used (not yet at its last use).
    /// Used to determine if a borrow can be released early.
    pub fn is_holder_active(&self, holder: &str) -> bool {
        self.ref_holders.contains_key(&Text::from(holder))
    }

    /// NLL: Inspect every possible referent; no branch may hide a local loan.
    pub fn get_held_borrows(&self, holder: &str) -> impl Iterator<Item = &Borrow> {
        self.ref_holders
            .get(&Text::from(holder))
            .into_iter()
            .flatten()
            .filter_map(|ref_id| self.ref_to_borrow.get(ref_id))
    }

    /// NLL: Release all borrows held by variables in a set.
    /// Used when a group of variables go out of use simultaneously.
    pub fn release_borrows_for_variables(&mut self, variables: &[&str]) {
        for var in variables {
            self.release_borrow_at_last_use(var);
        }
    }

    // ==================== Two-Phase Borrow Support ====================
    // Memory layout and reference representation: ThinRef (16 bytes) for sized types, FatRef (24 bytes) for unsized types — .6 - Two-phase borrows
    //

    // Two-phase borrows allow patterns like `vec.push(vec.len())`:
    // 1. First phase: "Reserve" mutable borrow of receiver
    // 2. During argument evaluation: Allow immutable borrows
    // 3. Second phase: Activate the mutable borrow for method execution

    /// Begin a two-phase borrow for a method receiver.
    /// During the two-phase period, additional immutable borrows are allowed.
    pub fn begin_two_phase_borrow(&mut self, target: impl Into<Text>, _span: Span) {
        let target = target.into();
        self.two_phase_borrows.insert(target);
    }

    /// End the two-phase borrow period and activate the full mutable borrow.
    pub fn end_two_phase_borrow(&mut self, target: impl Into<Text>) {
        let target = target.into();
        self.two_phase_borrows.remove(&target);
    }

    /// Check if a variable is in a two-phase borrow state.
    /// Used to allow additional immutable borrows during argument evaluation.
    pub fn is_in_two_phase_borrow(&self, target: &str) -> bool {
        self.two_phase_borrows.contains(&Text::from(target))
    }

    /// Release all field borrows for a target (NLL release for function calls).
    /// Temporary field loans can end at a call boundary. A named holder keeps
    /// its loan alive until its scope or a proven last use ends it.
    pub fn release_field_borrows_for_call(&mut self, target: &str) {
        let loans: List<_> = self
            .ref_to_borrow
            .values()
            .filter(|loan| {
                loan.target == target
                    && loan.field_path.is_some()
                    && !self.ref_id_to_holder.contains_key(&loan.id)
            })
            .map(|loan| loan.id)
            .collect();
        for loan in loans {
            self.release_borrow_by_id(loan);
        }
    }

    /// Clear all field borrows (simple NLL approximation).
    /// Called after each statement to allow borrow splitting across statements.
    /// Field borrows are only checked within the same statement.
    pub fn clear_field_borrows(&mut self) {
        // Collect all field borrow ref IDs first
        let loans: List<_> = self
            .ref_to_borrow
            .values()
            .filter(|loan| loan.field_path.is_some())
            .map(|loan| loan.id)
            .collect();
        for loan in loans {
            self.release_borrow_by_id(loan);
        }
    }

    /// Check if a variable has any active borrows
    pub fn has_active_borrows(&self, target: &str) -> bool {
        let target = Text::from(target);
        self.active_mut_borrows.contains_key(&target)
            || self.active_immut_borrows.contains_key(&target)
    }

    /// Check if a variable has an active mutable borrow
    pub fn has_mutable_borrow(&self, target: &str) -> bool {
        let target = Text::from(target);
        self.active_mut_borrows
            .get(&target)
            .map(|list| !list.is_empty())
            .unwrap_or(false)
    }

    /// Check if a variable has active immutable borrows
    pub fn has_immutable_borrows(&self, target: &str) -> bool {
        let target = Text::from(target);
        self.active_immut_borrows
            .get(&target)
            .map(|list| !list.is_empty())
            .unwrap_or(false)
    }

    /// Get the span of an existing mutable borrow (for error messages)
    pub fn get_mutable_borrow_span(&self, target: &str) -> Option<Span> {
        let target = Text::from(target);
        self.active_mut_borrows
            .get(&target)
            .and_then(|list| list.first())
            .map(|b| b.span)
    }

    /// Get the span of an existing immutable borrow (for error messages)
    pub fn get_immutable_borrow_span(&self, target: &str) -> Option<Span> {
        let target = Text::from(target);
        self.active_immut_borrows
            .get(&target)
            .and_then(|list| list.first())
            .map(|b| b.span)
    }

    /// Register a reborrow relationship (allows &mut from &mut)
    pub fn register_reborrow(&mut self, new_ref: impl Into<Text>, from_ref: impl Into<Text>) {
        self.reborrowed_from.insert(new_ref.into(), from_ref.into());
    }

    /// Check if borrowing would conflict with existing borrows
    /// Returns Some(error) if conflict exists, None if borrow is allowed
    pub fn check_borrow_allowed(
        &self,
        target: &str,
        is_mutable: bool,
        span: Span,
    ) -> Option<TypeError> {
        self.check_place_borrow(target, None, None, is_mutable, span)
    }

    /// A projection overlaps its ancestors and descendants. Independent fields
    /// or constant indices on the same binding can be written separately.
    pub(crate) fn check_place_borrow(
        &self,
        target: &str,
        binding: Maybe<u64>,
        projection: Option<&str>,
        mutable: bool,
        span: Span,
    ) -> Option<TypeError> {
        let conflict = self.overlapping_borrow(target, binding, projection, mutable)?;
        Some(TypeError::BorrowConflict {
            var: target.into(),
            existing_borrow_span: conflict.span,
            existing_is_mut: conflict.is_mutable,
            new_borrow_span: span,
            new_is_mut: mutable,
        })
    }

    pub(crate) fn overlapping_borrow(
        &self,
        target: &str,
        binding: Maybe<u64>,
        projection: Option<&str>,
        mutable: bool,
    ) -> Option<&Borrow> {
        let key = Text::from(target);
        self.active_mut_borrows
            .get(&key)
            .and_then(|loans| loans.iter().find(|loan| loan.overlaps_binding(binding)))
            .or_else(|| {
                self.active_immut_borrows
                    .get(&key)
                    .and_then(|loans| if mutable { loans.iter().find(|loan| loan.overlaps_binding(binding)) } else { None })
            })
            // Each reader owns a distinct loan, including two readers of
            // the same field in different scopes.
            .or_else(|| {
                self.ref_to_borrow.values().find(|loan| {
                    if loan.field_path.is_none()
                        || loan.target != key
                        || !loan.overlaps_binding(binding)
                        || (!mutable && !loan.is_mutable)
                    {
                        return false;
                    }
                    projections_overlap(projection, loan.field_path.as_deref())
                })
            })
    }

    /// A call may reborrow a field through an existing handle.
    /// Pin the original place across the parent's last use and the same
    /// projection on the handle while that handle remains accessible.
    /// Aggregate results have no scalar holder. They carry the original
    /// loan's ID through the lexical lifetime of the enclosing expression.
    pub(crate) fn retain_returned_place(
        &mut self, holder: Option<&str>, original: (Text, u64, &[Text]),
        through: Option<(&Text, Maybe<u64>, &[Text])>, mutable: bool, span: Span,
    ) -> Result<RefId, TypeError> {
        let path = |fields: &[Text]| (!fields.is_empty()).then(|| {
            Text::from(fields.iter().map(|name| name.as_str()).collect::<List<_>>().join("."))
        });
        let origin = (original.0, Some(original.1), path(original.2));
        let parent = through.map(|(name, binding, fields)| (name.clone(), binding, path(fields)));
        let parent_loans = through.and_then(|(name, _, _)| self.ref_holders.get(name));
        for (root, binding, field) in std::iter::once(&origin).chain(parent.as_ref()) {
            for borrow in self.ref_to_borrow.values() {
                if borrow.target != *root || !borrow.overlaps_binding(*binding) || (!mutable && !borrow.is_mutable) { continue; }
                if !projections_overlap(field.as_deref(), borrow.field_path.as_deref()) { continue; }
                // A reborrow may use the parent's own permission only on the
                // original place and only within the projection the parent holds.
                if *root == origin.0 && *binding == origin.1 && (!mutable || borrow.is_mutable)
                    && parent_loans.is_some_and(|loans| loans.contains(&borrow.id))
                    && borrow.field_path.as_deref().is_none_or(|prefix| field.as_deref().is_some_and(|child|
                        child == prefix || child.strip_prefix(prefix).is_some_and(|tail| tail.starts_with('.'))))
                {
                    continue;
                }
                return Err(TypeError::BorrowConflict {
                    var: root.clone(), existing_borrow_span: borrow.span,
                    existing_is_mut: borrow.is_mutable, new_borrow_span: span, new_is_mut: mutable,
                });
            }
        }
        let mut activate = |(root, binding, field)| {
            let loan = self.activate_place_loan(root, binding, field, mutable, span);
            if let Some(holder) = holder {
                self.register_holder(holder, loan);
            }
            loan
        };
        let original = activate(origin);
        if let Some(parent) = parent {
            activate(parent);
        }
        self.clear_last_borrow();
        Ok(original)
    }

    /// Clone the tracker for branch analysis
    pub fn clone_for_branch(&self) -> Self {
        self.clone()
    }

    /// Merge borrow states from two branches
    /// Borrows that exist in BOTH branches remain active
    pub fn merge_branch(&mut self, other: &BorrowTracker) {
        // For mutable borrows: keep only those present in both
        let mut to_remove_mut: Vec<Text> = Vec::new();
        for (target, _) in self.active_mut_borrows.iter() {
            if !other.active_mut_borrows.contains_key(target) {
                to_remove_mut.push(target.clone());
            }
        }
        for target in to_remove_mut {
            self.active_mut_borrows.remove(&target);
        }

        // For immutable borrows: keep only those present in both
        let mut to_remove_immut: Vec<Text> = Vec::new();
        for (target, _) in self.active_immut_borrows.iter() {
            if !other.active_immut_borrows.contains_key(target) {
                to_remove_immut.push(target.clone());
            }
        }
        for target in to_remove_immut {
            self.active_immut_borrows.remove(&target);
        }
    }

    // ==================== Internal Methods ====================

    fn register_borrow(&mut self, borrow: Borrow) {
        let ref_id = borrow.id;
        let target = borrow.target.clone();
        let is_mutable = borrow.is_mutable;
        let scope_depth = borrow.scope_depth;

        // Store in ref_to_borrow for lookups
        self.ref_to_borrow.insert(ref_id, borrow.clone());

        // Add to appropriate active borrows map
        if is_mutable {
            let mut_list = self.active_mut_borrows.entry(target).or_default();
            mut_list.push(borrow);
        } else {
            let immut_list = self.active_immut_borrows.entry(target).or_default();
            immut_list.push(borrow);
        }

        // Track by scope for cleanup
        let scope_borrows = self.borrows_by_scope.entry(scope_depth).or_default();
        scope_borrows.push(ref_id);
    }

    fn register_field_borrow(&mut self, field_key: Text, borrow: Borrow) {
        let ref_id = borrow.id;
        let scope_depth = borrow.scope_depth;

        self.last_borrow = List::from_iter([ref_id]);
        self.ref_to_borrow.insert(ref_id, borrow.clone());
        // Mutually exclusive branches may contribute different modes. Keep
        // the strongest live mode in this derived index, independent of order.
        self.field_borrows
            .entry(field_key)
            .and_modify(|current| {
                if borrow.is_mutable {
                    *current = borrow.clone();
                }
            })
            .or_insert(borrow);

        let scope_borrows = self.borrows_by_scope.entry(scope_depth).or_default();
        scope_borrows.push(ref_id);
    }

    fn release_borrow_by_id(&mut self, ref_id: RefId) {
        if let Some(borrow) = self.ref_to_borrow.remove(&ref_id) {
            let target = &borrow.target;

            if let Some(field_path) = &borrow.field_path {
                let field_key = Text::from(format!("{}.{}", target, field_path));
                // The field index is a view of live loans. Removing one reader
                // must not hide a sibling reader or a branch's alternative.
                if let Some(other) = self
                    .ref_to_borrow
                    .values()
                    .filter(|other| {
                        other.target == *target && other.field_path.as_ref() == Some(field_path)
                    })
                    .max_by_key(|other| other.is_mutable)
                    .cloned()
                {
                    self.field_borrows.insert(field_key, other);
                } else {
                    self.field_borrows.remove(&field_key);
                }
            } else if borrow.is_mutable {
                // Remove from mutable borrows
                if let Some(mut_list) = self.active_mut_borrows.get_mut(target) {
                    mut_list.retain(|b| b.id != ref_id);
                    if mut_list.is_empty() {
                        self.active_mut_borrows.remove(target);
                    }
                }
            } else {
                // Remove from immutable borrows
                if let Some(immut_list) = self.active_immut_borrows.get_mut(target) {
                    immut_list.retain(|b| b.id != ref_id);
                    if immut_list.is_empty() {
                        self.active_immut_borrows.remove(target);
                    }
                }
            }
        }
        for loans in self.borrows_by_scope.values_mut() {
            loans.retain(|id| *id != ref_id);
        }
        self.detach_holder(ref_id);
        self.last_borrow.retain(|id| *id != ref_id);
    }

    fn detach_holder(&mut self, ref_id: RefId) {
        if let Some(holder) = self.ref_id_to_holder.remove(&ref_id) {
            if let Some(loans) = self.ref_holders.get_mut(&holder) {
                loans.retain(|id| *id != ref_id);
                if loans.is_empty() {
                    self.ref_holders.remove(&holder);
                }
            }
        }
    }

    // ==================== Closure Capture Tracking ====================
    // Memory layout and reference representation: ThinRef (16 bytes) for sized types, FatRef (24 bytes) for unsized types — .5 - Closure captures

    /// Register a new closure and begin tracking its captures
    pub fn enter_closure(&mut self, is_move: bool) -> RefId {
        let closure_id = RefId::new();
        self.closure_captures
            .insert(closure_id, CaptureSet::new(is_move));
        // Track that we're inside this closure
        self.closure_scope_stack.push(closure_id);
        closure_id
    }

    /// Register a capture for the current closure being analyzed
    pub fn register_capture(
        &mut self,
        closure_id: RefId,
        target: impl Into<Text>,
        field_path: Option<Text>,
        mode: CaptureMode,
        span: Span,
    ) -> Result<(), TypeError> {
        let target = target.into();

        // Check for aliasing conflicts with existing borrows
        match mode {
            CaptureMode::Move => {
                // Move capture conflicts with any existing borrow
                if self.has_active_borrows(&target) {
                    return Err(TypeError::MoveWhileBorrowed {
                        var: target.clone(),
                        move_span: span,
                        borrow_span: self
                            .get_mutable_borrow_span(&target)
                            .or_else(|| self.get_immutable_borrow_span(&target))
                            .unwrap_or(span),
                    });
                }
            }
            CaptureMode::MutBorrow => {
                // Mutable capture conflicts with existing borrows
                if let Some(mut_borrows) = self.active_mut_borrows.get(&target) {
                    if let Some(existing) = mut_borrows.first() {
                        return Err(TypeError::BorrowConflict {
                            var: target.clone(),
                            existing_borrow_span: existing.span,
                            existing_is_mut: true,
                            new_borrow_span: span,
                            new_is_mut: true,
                        });
                    }
                }
                if let Some(immut_borrows) = self.active_immut_borrows.get(&target) {
                    if let Some(existing) = immut_borrows.first() {
                        return Err(TypeError::BorrowConflict {
                            var: target.clone(),
                            existing_borrow_span: existing.span,
                            existing_is_mut: false,
                            new_borrow_span: span,
                            new_is_mut: true,
                        });
                    }
                }
            }
            CaptureMode::Borrow => {
                // Immutable capture conflicts only with mutable borrows
                if let Some(mut_borrows) = self.active_mut_borrows.get(&target) {
                    if let Some(existing) = mut_borrows.first() {
                        return Err(TypeError::BorrowConflict {
                            var: target.clone(),
                            existing_borrow_span: existing.span,
                            existing_is_mut: true,
                            new_borrow_span: span,
                            new_is_mut: false,
                        });
                    }
                }
            }
        }

        // Register the capture in the closure's capture set
        let is_move_closure = self
            .closure_captures
            .get(&closure_id)
            .map(|cs| cs.is_move)
            .unwrap_or(false);

        if let Some(capture_set) = self.closure_captures.get_mut(&closure_id) {
            capture_set.add(Capture {
                target: target.clone(),
                field_path,
                mode,
                span,
            });
        }

        // Track which closures capture this variable - BUT only for borrow captures
        // Move closures MOVE the variable into the closure, so there's no ongoing
        // borrow to track. The variable becomes owned by the closure.
        // Spec: L0-critical/reference_system/access_rules/ref_closure_capture
        if !is_move_closure && !matches!(mode, CaptureMode::Move) {
            let captures = self.captured_by.entry(target).or_default();
            captures.push((closure_id, mode));
        }

        Ok(())
    }

    /// Exit closure analysis and return the capture set.
    /// NOTE: Captures are NOT removed from `captured_by` tracking here.
    /// The captures remain active until the scope containing the closure is exited,
    /// ensuring that mutations to captured variables are detected.
    /// Spec: L0-critical/reference_system/access_rules/ref_aliasing_closure
    pub fn exit_closure(&mut self, closure_id: RefId) -> Option<CaptureSet> {
        // Pop from scope stack
        if let Some(top_id) = self.closure_scope_stack.last() {
            if *top_id == closure_id {
                self.closure_scope_stack.pop();
            }
        }
        // Return the capture set but keep captures in captured_by
        // Captures will be cleaned up when the containing scope is exited
        self.closure_captures.remove(&closure_id)
    }

    /// A rejected closure has no value that can retain captures. Keep capture
    /// reservations belonging to other closures, including enclosing ones.
    pub fn cancel_closure(&mut self, closure_id: RefId) {
        self.exit_closure(closure_id);
        self.captured_by.retain(|_, captures| {
            captures.retain(|(owner, _)| *owner != closure_id);
            !captures.is_empty()
        });
    }

    /// Release all captures made by closures at the current scope level.
    /// Called when exiting a scope to clean up closure captures.
    pub fn release_closure_captures_at_scope(&mut self, _scope_depth: usize) {
        // For now, we don't track which captures belong to which scope
        // This is a simplified implementation - full NLL would track this
        // The captures will be cleaned up when the function returns
    }

    /// Check if a variable is currently captured by any closure.
    /// Returns false if we're INSIDE a closure that captures this variable,
    /// because using captured variables inside the closure is fine.
    /// Returns true only for code OUTSIDE the closure that tries to access
    /// a variable captured by the closure.
    /// Spec: L0-critical/reference_system/access_rules/ref_closure_capture
    pub fn is_captured(&self, target: &str) -> bool {
        let target_text = Text::from(target);

        // Get the list of closures that capture this variable
        if let Some(capture_list) = self.captured_by.get(&target_text) {
            if capture_list.is_empty() {
                return false;
            }

            // Check if we're inside one of the closures that captures this variable
            // If so, it's not a capture conflict - we're using the variable inside
            // the closure that captured it
            for (closure_id, _mode) in capture_list.iter() {
                if self.closure_scope_stack.contains(closure_id) {
                    // We're inside this closure - not a conflict
                    return false;
                }
            }

            // We're outside all closures that capture this variable - it IS captured
            true
        } else {
            false
        }
    }

    /// Check if we're currently inside any closure
    pub fn in_closure(&self) -> bool {
        !self.closure_scope_stack.is_empty()
    }

    /// Get the current closure ID if we're inside a closure
    pub fn current_closure_id(&self) -> Option<RefId> {
        self.closure_scope_stack.last().copied()
    }

    /// Get capture mode for a variable by a specific closure
    pub fn get_capture_mode(&self, closure_id: RefId, target: &str) -> Option<CaptureMode> {
        self.closure_captures
            .get(&closure_id)
            .and_then(|cs| cs.capture_mode(target))
    }

    // ==================== Iterator Invalidation Tracking ====================
    // CBGR checking: generation counter validation at each dereference, epoch-based tracking prevents wraparound — .2 - Iterator safety

    /// Register a new iterator over a collection
    pub fn register_iterator(
        &mut self,
        iter_var: impl Into<Text>,
        collection: impl Into<Text>,
        is_mutable: bool,
        span: Span,
    ) -> Result<RefId, TypeError> {
        let iter_var = iter_var.into();
        let collection = collection.into();

        // Check: no mutable borrow of the collection
        if let Some(mut_borrows) = self.active_mut_borrows.get(&collection) {
            if let Some(existing) = mut_borrows.first() {
                return Err(TypeError::BorrowConflict {
                    var: collection,
                    existing_borrow_span: existing.span,
                    existing_is_mut: true,
                    new_borrow_span: span,
                    new_is_mut: is_mutable,
                });
            }
        }

        // For mutable iterators, check no existing iterators on same collection
        if is_mutable {
            if let Some(existing_iter_id) = self.iterated_collections.get(&collection) {
                if let Some(existing_iter) = self
                    .active_iterators
                    .values()
                    .find(|it| it.id == *existing_iter_id)
                {
                    return Err(TypeError::Other(Text::from(format!(
                        "Cannot create mutable iterator over '{}': collection is already being iterated",
                        collection
                    ))));
                }
            }
        }

        let iter_id = RefId::new();
        let iterator = ActiveIterator {
            id: iter_id,
            iter_var: iter_var.clone(),
            collection: collection.clone(),
            is_mutable,
            span,
        };

        self.active_iterators.insert(iter_var, iterator);
        self.iterated_collections.insert(collection, iter_id);

        Ok(iter_id)
    }

    /// Check if modifying a collection would invalidate an iterator
    /// Returns E310 (BorrowConflict) since iterator invalidation is a form of aliasing violation:
    /// the iterator holds an immutable borrow of the collection, preventing mutation.
    /// Memory layout and reference representation: ThinRef (16 bytes) for sized types, FatRef (24 bytes) for unsized types — .4 - Iterator invalidation
    pub fn check_iterator_invalidation(
        &self,
        collection: &str,
        modification_span: Span,
    ) -> Result<(), TypeError> {
        if let Some(iter_id) = self.iterated_collections.get(&Text::from(collection)) {
            // Find the iterator
            for iterator in self.active_iterators.values() {
                if iterator.id == *iter_id {
                    // Return BorrowConflict (E310) - the iterator holds an immutable borrow
                    return Err(TypeError::BorrowConflict {
                        var: Text::from(collection),
                        existing_borrow_span: iterator.span,
                        existing_is_mut: false, // Iterator holds immutable borrow
                        new_borrow_span: modification_span,
                        new_is_mut: true, // Mutation requires mutable borrow
                    });
                }
            }
        }
        Ok(())
    }

    /// Release an iterator
    pub fn release_iterator(&mut self, iter_var: &str) {
        if let Some(iterator) = self.active_iterators.remove(&Text::from(iter_var)) {
            self.iterated_collections.remove(&iterator.collection);
        }
    }

    // ==================== Async Boundary Tracking ====================
    // Context checking: verifying all required contexts are provided at call sites — Async lifetime bounds

    /// Enter an async block or function
    pub fn enter_async_scope(&mut self) {
        self.async_scope_depth += 1;
    }

    /// Exit an async block or function
    pub fn exit_async_scope(&mut self) {
        if self.async_scope_depth > 0 {
            self.async_scope_depth -= 1;
            // Clear async borrows for this scope
            self.async_borrows
                .retain(|ab| ab.async_scope < self.async_scope_depth);
        }
    }

    /// Enter an await expression, retaining the enclosing state for nested awaits.
    pub fn enter_await(&mut self) -> bool {
        std::mem::replace(&mut self.in_await, true)
    }

    /// Mark that we're exiting an await expression
    pub fn exit_await(&mut self, enclosing: bool) {
        self.in_await = enclosing;
    }

    /// Check if we're inside an async context
    pub fn in_async(&self) -> bool {
        self.async_scope_depth > 0
    }

    /// Track a borrow that might cross an await point
    /// Returns error if borrow is not Send-safe for async
    pub fn track_async_borrow(&mut self, borrow: Borrow, is_send: bool) -> Result<(), TypeError> {
        if self.async_scope_depth > 0 && !is_send {
            // Non-Send borrow in async context
            return Err(TypeError::Other(Text::from(format!(
                "Cannot borrow '{}' across await point: type is not Send",
                borrow.target
            ))));
        }

        if self.async_scope_depth > 0 {
            self.async_borrows.push(AsyncBorrow {
                borrow,
                crosses_await: self.in_await,
                async_scope: self.async_scope_depth,
            });
        }

        Ok(())
    }

    /// Check all borrows before an await point
    /// Non-Send borrows that cross await points are errors
    pub fn check_await_safety(&self) -> Result<(), TypeError> {
        for async_borrow in self.async_borrows.iter() {
            if async_borrow.crosses_await {
                // This borrow was created before an await and is still active
                // Caller should verify it's Send
                // For now we just track, actual Send checking is in type system
            }
        }
        Ok(())
    }

    // ==================== Send/Sync Checking ====================
    // Escape analysis: compiler proves reference safety at compile time, enabling promotion from &T to &checked T (zero cost) — Thread safety

    /// Check if sharing a borrow would violate thread safety
    pub fn check_thread_safety(
        &self,
        target: &str,
        needs_send: bool,
        needs_sync: bool,
    ) -> Result<(), TypeError> {
        // If we have a mutable borrow and need Sync, that's an error
        // (mutable borrows aren't Sync)
        if needs_sync {
            if let Some(mut_borrows) = self.active_mut_borrows.get(&Text::from(target)) {
                if !mut_borrows.is_empty() {
                    return Err(TypeError::Other(Text::from(format!(
                        "Cannot share '{}' across threads: mutable borrow is not Sync",
                        target
                    ))));
                }
            }
        }

        // Note: Send checking requires type information, not just borrow tracking
        // The actual Send check is done in the type system, this just provides context

        Ok(())
    }
}

impl Default for BorrowTracker {
    fn default() -> Self {
        Self::new()
    }
}

/// Alias analysis result
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AliasResult {
    /// Definitely no aliasing
    NoAlias,
    /// Might alias (conservative)
    MayAlias,
    /// Definitely aliases
    MustAlias,
}

/// Analyze whether two paths may alias
pub fn analyze_alias(path1: &str, path2: &str) -> AliasResult {
    if path1 == path2 {
        return AliasResult::MustAlias;
    }

    // Check if one is a prefix of the other (field access)
    // e.g., "x" and "x.field" -> MustAlias (field is part of x)
    if path1.starts_with(&format!("{}.", path2)) || path2.starts_with(&format!("{}.", path1)) {
        return AliasResult::MustAlias;
    }

    // Same base, different fields -> NoAlias
    // e.g., "x.a" and "x.b" -> NoAlias
    let parts1: Vec<&str> = path1.split('.').collect();
    let parts2: Vec<&str> = path2.split('.').collect();

    if !parts1.is_empty() && !parts2.is_empty() && parts1[0] == parts2[0] {
        // Same base variable
        if parts1.len() > 1 && parts2.len() > 1 && parts1[1] != parts2[1] {
            // Different fields
            return AliasResult::NoAlias;
        }
    }

    // Different base variables -> NoAlias
    if !parts1.is_empty() && !parts2.is_empty() && parts1[0] != parts2[0] {
        return AliasResult::NoAlias;
    }

    // Conservative: MayAlias
    AliasResult::MayAlias
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::span::FileId;

    fn dummy_span() -> Span {
        Span::new(0, 1, FileId::dummy())
    }

    #[test]
    fn cancelling_a_nested_closure_keeps_other_capture_reservations() {
        let mut tracker = BorrowTracker::new();
        let outer = tracker.enter_closure(false);
        tracker
            .register_capture(outer, "shared", None, CaptureMode::Borrow, dummy_span())
            .unwrap();
        let inner = tracker.enter_closure(false);
        tracker
            .register_capture(inner, "shared", None, CaptureMode::Borrow, dummy_span())
            .unwrap();
        tracker
            .register_capture(inner, "only_inner", None, CaptureMode::Borrow, dummy_span())
            .unwrap();
        tracker.cancel_closure(inner);
        assert_eq!(tracker.current_closure_id(), Some(outer));
        assert!(!tracker.is_captured("only_inner"));
        tracker.exit_closure(outer);
        assert!(tracker.is_captured("shared"));
        assert!(!tracker.in_closure());
    }

    #[test]
    fn test_immutable_borrows_allowed() {
        let mut tracker = BorrowTracker::new();

        // Multiple immutable borrows should be allowed
        assert!(tracker.borrow_immut("x", dummy_span()).is_ok());
        assert!(tracker.borrow_immut("x", dummy_span()).is_ok());
        assert!(tracker.borrow_immut("x", dummy_span()).is_ok());
    }

    #[test]
    fn test_mutable_borrow_conflict() {
        let mut tracker = BorrowTracker::new();

        // First mutable borrow should succeed
        assert!(tracker.borrow_mut("x", dummy_span()).is_ok());

        // Second mutable borrow should fail
        assert!(tracker.borrow_mut("x", dummy_span()).is_err());
    }

    #[test]
    fn test_mut_after_immut_conflict() {
        let mut tracker = BorrowTracker::new();

        // Immutable borrow
        assert!(tracker.borrow_immut("x", dummy_span()).is_ok());

        // Mutable borrow should fail
        assert!(tracker.borrow_mut("x", dummy_span()).is_err());
    }

    #[test]
    fn test_immut_after_mut_conflict() {
        let mut tracker = BorrowTracker::new();

        // Mutable borrow
        assert!(tracker.borrow_mut("x", dummy_span()).is_ok());

        // Immutable borrow should fail
        assert!(tracker.borrow_immut("x", dummy_span()).is_err());
    }

    #[test]
    fn test_field_borrows_different_fields() {
        let mut tracker = BorrowTracker::new();

        // Borrow different fields should succeed
        assert!(tracker.borrow_field_mut("point", "x", dummy_span()).is_ok());
        assert!(tracker.borrow_field_mut("point", "y", dummy_span()).is_ok());
    }

    #[test]
    fn test_field_borrow_same_field_conflict() {
        let mut tracker = BorrowTracker::new();

        // First field borrow
        assert!(tracker.borrow_field_mut("point", "x", dummy_span()).is_ok());

        // Same field again should fail
        assert!(
            tracker
                .borrow_field_mut("point", "x", dummy_span())
                .is_err()
        );
    }

    #[test]
    fn test_scope_release() {
        let mut tracker = BorrowTracker::new();

        tracker.enter_scope();
        assert!(tracker.borrow_mut("x", dummy_span()).is_ok());
        tracker.exit_scope();

        // After scope exit, borrow should be released
        assert!(tracker.borrow_mut("x", dummy_span()).is_ok());
    }

    #[test]
    fn test_alias_analysis() {
        assert_eq!(analyze_alias("x", "x"), AliasResult::MustAlias);
        assert_eq!(analyze_alias("x", "x.field"), AliasResult::MustAlias);
        assert_eq!(analyze_alias("x.a", "x.b"), AliasResult::NoAlias);
        assert_eq!(analyze_alias("x", "y"), AliasResult::NoAlias);
    }
}
