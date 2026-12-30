//! Exact VM root enumeration and non-moving shadow-marking audit (T6606).
//!
//! This module implements Step 1 of Track 4: enumerating every VM root domain
//! and performing an explicit iterative (non-recursive, bounded worklist)
//! shadow mark over live heap objects WITHOUT mutating object headers, CBGR
//! generations/epochs, or freeing memory.
//!
//! Key invariants enforced:
//! - Active and suspended register files are scanned ONLY over live register
//!   slots (`0..top` when flat, or `0..live_slots[p]` per physical page when
//!   paged) — popped/dead register slots above `top` are excluded.
//! - Packed scalar arrays (`U8..F64`, `BOOL`, `CHAR`), `TENSOR_PAYLOAD`
//!   objects, and raw byte tails of `TEXT`/`BYTE_SLICE` are NEVER scanned as
//!   `Value` slots, preventing bit-pattern false retention.
//! - `ThinRef`/`FatRef` and projection tickets resolve to live heap owners
//!   ONLY when their CBGR `(generation, epoch)` and live membership still
//!   hold — stale/revoked handles never revive retired objects.
//! - Every root category can be selectively disabled via [`ShadowMarkFilter`]
//!   so negative-control tests can prove that omitting any root domain is
//!   immediately detected.

use super::heap::{
    OBJECT_HEADER_SIZE, ObjectFlags, ObjectHeader, TEXT_RECORD_SIZE, byte_slice_payload,
    closure_header, text_record_cap, text_record_payload, variant_header_pair,
};
use super::state::InterpreterState;
use crate::types::TypeId;
use crate::value::Value;
use std::ptr::NonNull;
use verum_common::{List, Map, Set};

/// Distinct VM root domains enumerated during exact root scanning.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RootCategory {
    /// Live register slots of active and suspended task frames.
    Registers,
    /// Internal interpreter TLS slots (`state.tls_slots`).
    TlsSlots,
    /// Persistent program static slots (`state.program_slots`).
    ProgramSlots,
    /// User-visible TLS slots (`state.user_tls_slots`).
    UserTlsSlots,
    /// Constant-pool literal cache (`state.literal_cache`).
    LiteralCache,
    /// Shared boxed word cache (`state.word_results`).
    WordResults,
    /// Active scoped dependency-injection context bindings (`state.context_stack`).
    ContextStack,
    /// Pending thrown exception or runtime panic ticket (`state.current_exception`).
    CurrentException,
    /// Variadic argument stack (`state.arg_stack`).
    ArgStack,
    /// Pending struct-field drop queue (`state.pending_drops`).
    PendingDrops,
    /// Transient single-use deref-hop receiver (`state.pending_deref_receiver`).
    PendingDerefReceiver,
    /// Most recent `EqG` operands retained for `Assert` diagnostics (`state.last_generic_eq`).
    LastGenericEq,
    /// Heap-materialized escape cells for returned local refs (`state.escape_cells`).
    EscapeCells,
    /// Spawned async tasks (`state.tasks`: saved regs, args, results, closures, contexts).
    Tasks,
    /// Suspended cooperative task continuations (`state.task_continuations`).
    TaskContinuations,
    /// Active generators (`state.generators`: saved regs, yielded/return values, contexts).
    Generators,
    /// Active structured-concurrency nurseries (`state.nurseries`).
    Nurseries,
    /// Scripting host globals, re-entrant host callbacks, and mounted script engines.
    HostBridge,
    /// Heap-owned side tables: owned packets, exposed projections, and live FFI buffers.
    HeapSideTables,
    /// Raw static-mut mirror cells and native scalar statics (`static_mut_cells`, `static_mut_wide_cells`, `static_scalars`).
    StaticMutMirrors,
    /// Live `cbgr_allocate` / `cbgr_alloc_zeroed` bridge buffers (`state.cbgr_bridge_extents`)
    /// backing manual stdlib storage (`Map.entries`, `List.data`, `Deque`, `Heap`, `Shared`).
    CbgrBridgeBuffers,
}

impl RootCategory {
    /// Complete ordered list of all exact VM root domains.
    pub const ALL: &'static [RootCategory] = &[
        Self::Registers,
        Self::TlsSlots,
        Self::ProgramSlots,
        Self::UserTlsSlots,
        Self::LiteralCache,
        Self::WordResults,
        Self::ContextStack,
        Self::CurrentException,
        Self::ArgStack,
        Self::PendingDrops,
        Self::PendingDerefReceiver,
        Self::LastGenericEq,
        Self::EscapeCells,
        Self::Tasks,
        Self::TaskContinuations,
        Self::Generators,
        Self::Nurseries,
        Self::HostBridge,
        Self::HeapSideTables,
        Self::StaticMutMirrors,
        Self::CbgrBridgeBuffers,
    ];
}

/// Filter selecting which [`RootCategory`] domains participate in a shadow mark.
///
/// Production shadow-marking uses [`ShadowMarkFilter::all()`]. Negative-control
/// tests use [`ShadowMarkFilter::without`] to verify that omitting any required
/// root domain visibly drops objects rooted exclusively in that domain.
#[derive(Debug, Clone)]
pub struct ShadowMarkFilter {
    enabled: Set<RootCategory>,
}

impl ShadowMarkFilter {
    /// Enable every VM root category.
    pub fn all() -> Self {
        let mut enabled = Set::new();
        for &cat in RootCategory::ALL {
            enabled.insert(cat);
        }
        Self { enabled }
    }

    /// Return a copy of this filter with `category` omitted.
    pub fn without(mut self, category: RootCategory) -> Self {
        self.enabled.remove(&category);
        self
    }

    /// Returns true if `category` is enabled.
    #[inline]
    pub fn includes(&self, category: RootCategory) -> bool {
        self.enabled.contains(&category)
    }
}

/// Result of a non-moving, read-only shadow mark over [`InterpreterState::heap`].
#[derive(Debug, Clone)]
pub struct ShadowMarkReport {
    /// Total live allocations currently registered in `heap`.
    pub total_live_objects: usize,
    /// Exact `ObjectHeader` base addresses reachable from the enabled roots.
    pub reachable_objects: Set<usize>,
    /// Exact `ObjectHeader` base addresses live in `heap` but unreachable from roots.
    pub unreachable_objects: Set<usize>,
    /// Number of raw root entries inspected per enabled [`RootCategory`].
    pub roots_by_category: Map<RootCategory, usize>,
    /// Peak explicit worklist length observed during iterative graph traversal.
    pub max_worklist_depth: usize,
    /// Number of non-Value packed/opaque objects whose interiors were skipped.
    pub packed_objects_skipped: usize,
}

impl ShadowMarkReport {
    /// Returns true if the heap object at `header_addr` was marked reachable.
    #[inline]
    pub fn is_reachable(&self, header_addr: usize) -> bool {
        self.reachable_objects.contains(&header_addr)
    }

    /// Returns true if the heap object at `header_addr` is live but unreachable.
    #[inline]
    pub fn is_unreachable(&self, header_addr: usize) -> bool {
        self.unreachable_objects.contains(&header_addr)
    }
}

fn is_packed_scalar(header: &ObjectHeader) -> bool {
    let tid = header.type_id;
    // A nominal UNIT does not specify an element layout. Follow only
    // producer-declared slots, never pointer-like bits in raw UNIT bytes.
    if tid == TypeId::UNIT {
        return !header.has_unit_slots() && !header.flags.contains(ObjectFlags::VARIANT);
    }
    matches!(
        tid,
        TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64
            | TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::F32
            | TypeId::F64
            | TypeId::BOOL
            | TypeId::CHAR
    )
}

struct ShadowTracer<'a> {
    state: &'a InterpreterState,
    byte_trace: super::heap::ByteTrace,
    marked: Set<usize>,
    worklist: List<NonNull<ObjectHeader>>,
    roots_by_category: Map<RootCategory, usize>,
    max_worklist_depth: usize,
    packed_objects_skipped: usize,
}

impl<'a> ShadowTracer<'a> {
    fn new(state: &'a InterpreterState) -> Self {
        Self {
            state,
            byte_trace: Default::default(),
            marked: Set::new(),
            worklist: List::new(),
            roots_by_category: Map::new(),
            max_worklist_depth: 0,
            packed_objects_skipped: 0,
        }
    }

    #[inline]
    fn bump(&mut self, cat: RootCategory) {
        *self.roots_by_category.entry(cat).or_insert(0) += 1;
    }

    fn mark_header_ptr(&mut self, ptr: NonNull<ObjectHeader>) {
        let addr = ptr.as_ptr().addr();
        if self.marked.insert(addr) {
            self.worklist.push(ptr);
            if self.worklist.len() > self.max_worklist_depth {
                self.max_worklist_depth = self.worklist.len();
            }
        }
    }

    fn mark_header_addr(&mut self, addr: usize) {
        let raw = addr as *const ObjectHeader;
        if self.state.heap.contains(raw)
            && let Some(nn) = NonNull::new(raw as *mut ObjectHeader)
        {
            self.mark_header_ptr(nn);
        }
    }

    /// Resolve any tagged VM `Value` to zero or more exact live heap objects.
    /// Never dereferences unvalidated integers, stale CBGR handles, or foreign pointers.
    fn trace_value(&mut self, v: Value) {
        if v.is_regular_ptr() {
            let ptr = v.as_ptr::<ObjectHeader>();
            if self.state.heap.contains(ptr) {
                if let Some(nn) = NonNull::new(ptr) {
                    self.mark_header_ptr(nn);
                }
            } else if let Some(owner) = self
                .state
                .heap
                .resolve_live_interior_owner(ptr.cast::<u8>())
            {
                self.mark_header_ptr(owner);
            }
            return;
        }
        if v.is_projected_slot() {
            let mut owners = List::new();
            self.state
                .heap
                .visit_projection_ticket_owners(v, |addr| owners.push(addr));
            for addr in owners {
                self.mark_header_addr(addr);
            }
            return;
        }
        if let Some(thin) = v.try_as_thin_ref() {
            if let Some(owner) = self.state.heap.resolve_live_ref_owner(
                thin.ptr,
                thin.generation,
                thin.epoch(),
            ) {
                self.mark_header_ptr(owner);
            }
            return;
        }
        if let Some(fat) = v.try_as_fat_ref()
            && let Some(owner) = self.state.heap.live_fat_ref_owner(fat)
        {
            self.mark_header_ptr(owner);
        }
    }

    fn root_value(&mut self, cat: RootCategory, v: Value) {
        self.bump(cat);
        self.trace_value(v);
    }

    fn root_raw_word(&mut self, cat: RootCategory, raw: u64) {
        self.bump(cat);
        let addr = raw as usize;
        if addr != 0 {
            // Check exact live heap header address or interior pointer first, then valid tagged Value.
            if self.state.heap.contains(addr as *const ObjectHeader) {
                self.mark_header_addr(addr);
            } else if let Some(owner) = self
                .state
                .heap
                .resolve_live_interior_owner(addr as *const u8)
            {
                self.mark_header_ptr(owner);
            }
            let v = Value::from_bits(raw);
            if v.is_regular_ptr() || v.is_projected_slot() || v.is_thin_ref() || v.is_fat_ref() {
                self.trace_value(v);
            }
        }
    }

    fn collect_roots(&mut self, filter: &ShadowMarkFilter) {
        let s = self.state;

        if filter.includes(RootCategory::Registers) {
            let mut vals = List::new();
            s.registers.visit_live_values(|v| vals.push(v));
            for v in vals {
                self.root_value(RootCategory::Registers, v);
            }
        }

        if filter.includes(RootCategory::TlsSlots) {
            for cell in s.tls_slots.values() {
                self.root_value(RootCategory::TlsSlots, cell.get());
            }
        }

        if filter.includes(RootCategory::ProgramSlots) {
            for cell in s.program_slots.values() {
                self.root_value(RootCategory::ProgramSlots, cell.get());
            }
        }

        if filter.includes(RootCategory::UserTlsSlots) {
            for &v in s.user_tls_slots.values() {
                self.root_value(RootCategory::UserTlsSlots, v);
            }
        }

        if filter.includes(RootCategory::LiteralCache) {
            for slot in &s.literal_cache {
                if let Some(v) = *slot {
                    self.root_value(RootCategory::LiteralCache, v);
                }
            }
        }

        if filter.includes(RootCategory::WordResults) {
            for &v in s.word_results.values() {
                self.root_value(RootCategory::WordResults, v);
            }
        }

        if filter.includes(RootCategory::ContextStack) {
            let mut vals = List::new();
            s.context_stack.visit_present_values(|v| vals.push(v));
            for v in vals {
                self.root_value(RootCategory::ContextStack, v);
            }
        }

        if filter.includes(RootCategory::CurrentException)
            && let Some(exc) = &s.current_exception
        {
            let mut vals = List::new();
            exc.visit_roots(|v| vals.push(v));
            for v in vals {
                self.root_value(RootCategory::CurrentException, v);
            }
        }

        if filter.includes(RootCategory::ArgStack) {
            for &v in &s.arg_stack {
                self.root_value(RootCategory::ArgStack, v);
            }
        }

        if filter.includes(RootCategory::PendingDrops) {
            for &v in &s.pending_drops {
                self.root_value(RootCategory::PendingDrops, v);
            }
        }

        if filter.includes(RootCategory::PendingDerefReceiver)
            && let Some(v) = s.pending_deref_receiver
        {
            self.root_value(RootCategory::PendingDerefReceiver, v);
        }

        if filter.includes(RootCategory::LastGenericEq)
            && let Some((_, lhs, rhs, _)) = s.last_generic_eq
        {
            self.root_value(RootCategory::LastGenericEq, lhs);
            self.root_value(RootCategory::LastGenericEq, rhs);
        }

        if filter.includes(RootCategory::EscapeCells) {
            for cell in &s.escape_cells {
                // SAFETY: VM root scan runs at a synchronous safepoint with
                // shared `&InterpreterState`; no mutating dispatch is active.
                let v = unsafe { *cell.get() };
                self.root_value(RootCategory::EscapeCells, v);
            }
        }

        if filter.includes(RootCategory::Tasks) {
            for task in s.tasks.iter_tasks() {
                for &v in &task.saved_registers {
                    self.root_value(RootCategory::Tasks, v);
                }
                if let Some(v) = task.result {
                    self.root_value(RootCategory::Tasks, v);
                }
                if let Some(v) = task.thrown_value {
                    self.root_value(RootCategory::Tasks, v);
                }
                for &v in &task.arg_values {
                    self.root_value(RootCategory::Tasks, v);
                }
                if let Some(v) = task.closure_val {
                    self.root_value(RootCategory::Tasks, v);
                }
                for ctx in &task.saved_contexts {
                    self.root_value(RootCategory::Tasks, ctx.value);
                }
            }
        }

        if filter.includes(RootCategory::TaskContinuations) {
            for cont in s.task_continuations.values() {
                let mut vals = List::new();
                cont.visit_roots(|v| vals.push(v));
                for v in vals {
                    self.root_value(RootCategory::TaskContinuations, v);
                }
            }
        }

        if filter.includes(RootCategory::Generators) {
            for gen_inst in s.generators.iter_generators() {
                for &v in &gen_inst.saved_registers {
                    self.root_value(RootCategory::Generators, v);
                }
                if let Some(v) = gen_inst.yielded_value {
                    self.root_value(RootCategory::Generators, v);
                }
                if let Some(v) = gen_inst.return_value {
                    self.root_value(RootCategory::Generators, v);
                }
                for ctx in &gen_inst.saved_contexts {
                    self.root_value(RootCategory::Generators, ctx.value);
                }
            }
        }

        if filter.includes(RootCategory::Nurseries) {
            for nursery in s.nurseries.iter_nurseries() {
                if let Some(v) = nursery.accumulated_error {
                    self.root_value(RootCategory::Nurseries, v);
                }
                for task in &nursery.tasks {
                    if let Some(v) = task.result {
                        self.root_value(RootCategory::Nurseries, v);
                    }
                    if let Some(v) = task.error {
                        self.root_value(RootCategory::Nurseries, v);
                    }
                    if let Some(v) = task.closure_val {
                        self.root_value(RootCategory::Nurseries, v);
                    }
                }
            }
        }

        if filter.includes(RootCategory::HostBridge) {
            for &v in s.host_globals.values() {
                self.root_value(RootCategory::HostBridge, v);
            }
            if let Some(ctx) = &s.host_call_ctx {
                for callable in ctx.host_fns.values() {
                    self.root_value(RootCategory::HostBridge, callable.raw_value());
                }
            }
            for engine_arc in s.script_engines.values() {
                if let Ok(engine) = engine_arc.try_lock() {
                    for callable in engine.host_fns.values() {
                        self.root_value(RootCategory::HostBridge, callable.raw_value());
                    }
                }
            }
        }

        if filter.includes(RootCategory::HeapSideTables) {
            let mut packet_addrs = List::new();
            let mut packet_vals = List::new();
            s.heap.visit_owned_packet_roots(|addr, val| {
                packet_addrs.push(addr);
                packet_vals.push(val);
            });
            for addr in packet_addrs {
                self.bump(RootCategory::HeapSideTables);
                self.mark_header_addr(addr);
            }
            for val in packet_vals {
                self.root_value(RootCategory::HeapSideTables, val);
            }

            let mut proj_objs = List::new();
            let mut proj_vals = List::new();
            s.heap.visit_exposed_projection_roots(
                |addr| proj_objs.push(addr),
                |val| proj_vals.push(val),
            );
            for addr in proj_objs {
                self.bump(RootCategory::HeapSideTables);
                self.mark_header_addr(addr);
            }
            for val in proj_vals {
                self.root_value(RootCategory::HeapSideTables, val);
            }

            #[cfg(feature = "ffi")]
            for buf in &s.ffi_array_buffers {
                if !buf.array_obj_ptr.is_null() {
                    self.bump(RootCategory::HeapSideTables);
                    self.mark_header_addr(buf.array_obj_ptr as usize);
                }
            }
        }

        if filter.includes(RootCategory::StaticMutMirrors) {
            for cell in s.static_mut_cells.values() {
                // SAFETY: VM root scan is synchronous with shared `&InterpreterState`.
                let raw = unsafe { *cell.get() };
                self.root_raw_word(RootCategory::StaticMutMirrors, raw);
            }
            for slice in s.static_mut_wide_cells.values() {
                for cell in slice.iter() {
                    // SAFETY: VM root scan is synchronous with shared `&InterpreterState`.
                    let raw = unsafe { *cell.get() };
                    self.root_raw_word(RootCategory::StaticMutMirrors, raw);
                }
            }
            let mut scalar_words = List::new();
            s.static_scalars.visit_raw_words(|w| scalar_words.push(w));
            for raw in scalar_words {
                self.root_raw_word(RootCategory::StaticMutMirrors, raw);
            }
        }

        if filter.includes(RootCategory::CbgrBridgeBuffers) {
            for (&base, &size) in s.cbgr_bridge_extents.entries() {
                if base == 0 || size < std::mem::size_of::<u64>() {
                    continue;
                }
                let word_count = size / std::mem::size_of::<u64>();
                let ptr = base as *const u64;
                for i in 0..word_count {
                    // SAFETY: `cbgr_bridge_extents` is maintained in lockstep with
                    // `cbgr_user_allocate`/`cbgr_user_deallocate` and removed before
                    // `dealloc`, and `i * 8 + 8 <= size`. `read_unaligned` avoids UB
                    // on sub-8-byte aligned user buffers.
                    let raw = unsafe { ptr.add(i).read_unaligned() };
                    if raw != 0 {
                        self.root_raw_word(RootCategory::CbgrBridgeBuffers, raw);
                    }
                }
            }
        }
    }

    /// Iterative object-graph traversal (explicit worklist, zero native recursion).
    fn drain_worklist(&mut self) {
        while let Some(obj_ptr) = self.worklist.pop() {
            // SAFETY: `obj_ptr` was validated against `self.state.heap` before enqueue.
            let header = unsafe { obj_ptr.as_ref() };
            if !header.is_valid() {
                continue;
            }
            let base = obj_ptr.as_ptr().cast::<u8>();
            let size = header.size as usize;
            let tid = header.type_id;

            // 1. Opaque Rust tensor handles and packed scalar arrays contain NO Value slots.
            if header.has_tensor_payload() || is_packed_scalar(header) {
                self.packed_objects_skipped += 1;
                continue;
            }

            // 2. TEXT record: 3 header fields `{ptr, len, cap}` + inline UTF-8 bytes.
            //    Trace only the backing pointer owner; NEVER scan UTF-8 bytes as Values.
            if tid == TypeId::TEXT {
                self.packed_objects_skipped += 1;
                if size >= TEXT_RECORD_SIZE {
                    // SAFETY: `tid == TEXT` and `size >= TEXT_RECORD_SIZE`.
                    if let Some((ptr, len)) = unsafe { text_record_payload(base) }
                        // SAFETY: the same live three-slot Text record as above.
                        && let Some(owner) = self.state.heap.text_buffer_owner(ptr, len, unsafe {
                            text_record_cap(base)
                        })
                    {
                        self.mark_header_ptr(owner);
                    }
                }
                continue;
            }

            // 3. BYTE_SLICE descriptor: `[ptr: *u8][len: u64][optional inline bytes...]`.
            //    Trace only the backing byte owner; NEVER scan byte payload as Values.
            if tid == TypeId::BYTE_SLICE {
                self.packed_objects_skipped += 1;
                if size >= 16 {
                    // SAFETY: `tid == BYTE_SLICE` and `size >= 16`.
                    let (ptr, len) = unsafe { byte_slice_payload(base) };
                    if let Ok(count) = usize::try_from(len)
                        && let Some(owner) =
                            self.state.heap.byte_view_owner(ptr, count, &mut self.byte_trace)
                    {
                        self.mark_header_ptr(owner);
                    }
                }
                continue;
            }

            // 4. Closure: `[func_id: u32][capture_count: u32][captures: Value * N][optional TypeRef trailer]`.
            //    Trace ONLY the `capture_count` Value slots; skip header and lexical trailer.
            if tid == TypeId(0xC000) {
                if size >= 8 {
                    // SAFETY: verified live closure with >= 8 bytes of payload.
                    let (_, captures) = unsafe { closure_header(base) };
                    let max_slots = (size - 8) / std::mem::size_of::<Value>();
                    let count = (captures as usize).min(max_slots);
                    // SAFETY: `count * 8 + 8 <= size`.
                    let payload = unsafe {
                        std::slice::from_raw_parts(
                            base.add(OBJECT_HEADER_SIZE + 8) as *const Value,
                            count,
                        )
                    };
                    for &v in payload {
                        self.trace_value(v);
                    }
                }
                continue;
            }

            // 5. Sum-type variant: `[tag: u32][field_count: u32][payload: Value * N]`.
            if header.flags.contains(ObjectFlags::VARIANT) {
                if size >= 8 {
                    // SAFETY: verified live variant with >= 8 bytes of payload.
                    let (_, fields) = unsafe { variant_header_pair(base) };
                    let max_slots = (size - 8) / std::mem::size_of::<Value>();
                    let count = (fields as usize).min(max_slots);
                    let payload = unsafe {
                        std::slice::from_raw_parts(
                            base.add(OBJECT_HEADER_SIZE + 8) as *const Value,
                            count,
                        )
                    };
                    for &v in payload {
                        self.trace_value(v);
                    }
                }
                continue;
            }

            // 6. A packed byte buffer may contain a bit-for-bit copy of a
            // valid descriptor. Only the producer of Value slots can authorize
            // tracing its third field. Length and capacity never confer layout.
            if tid == TypeId::BYTE_LIST {
                if !header.flags.contains(ObjectFlags::HAS_REFS)
                    || size != 3 * std::mem::size_of::<Value>()
                {
                    self.packed_objects_skipped += 1;
                    continue;
                }
                // SAFETY: a live three-slot descriptor, including slot 2.
                let word = unsafe { base.add(OBJECT_HEADER_SIZE).cast::<Value>().add(2).read() };
                let data = if word.is_regular_ptr() {
                    Some(word.as_ptr::<u8>())
                } else {
                    word.try_as_u128_bits()
                        .and_then(|addr| usize::try_from(addr).ok())
                        .map(|addr| addr as *mut u8)
                };
                // Like Storage::from_owner, accept either a header or its
                // exact data address. An address is only a lookup key.
                if let Some(ptr) = data
                    && let Some(owner) = self.state.heap.backing_view(ptr).owner
                {
                    self.mark_header_addr(owner.addr());
                }
                continue;
            }

            // 7. General Value-slot records, tuples, Lists, Arrays, Maps, Sets,
            //    HASH_BUCKETS, and NATIVE_ITERATOR objects.
            let slot_count = size / std::mem::size_of::<Value>();
            if slot_count > 0 {
                // SAFETY: `ObjectHeader` is 8-aligned, `OBJECT_HEADER_SIZE == 24`,
                // and `slot_count * 8 <= size`.
                let slots = unsafe {
                    std::slice::from_raw_parts(
                        base.add(OBJECT_HEADER_SIZE) as *const Value,
                        slot_count,
                    )
                };
                for &v in slots {
                    self.trace_value(v);
                }
            }
        }
    }

    fn finish(self) -> ShadowMarkReport {
        let mut total_live_objects = 0usize;
        let mut unreachable_objects = Set::new();
        for ptr in self.state.heap.live_object_headers() {
            total_live_objects += 1;
            let addr = ptr.as_ptr().addr();
            if !self.marked.contains(&addr) {
                unreachable_objects.insert(addr);
            }
        }
        ShadowMarkReport {
            total_live_objects,
            reachable_objects: self.marked,
            unreachable_objects,
            roots_by_category: self.roots_by_category,
            max_worklist_depth: self.max_worklist_depth,
            packed_objects_skipped: self.packed_objects_skipped,
        }
    }
}

/// Summary of an opt-in non-moving safepoint sweep backed by exact root
/// enumeration (T6606).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SafepointCollectionReport {
    /// Live heap objects before the safepoint sweep.
    pub live_before: usize,
    /// Live heap objects remaining after the safepoint sweep.
    pub live_after: usize,
    /// Confirmed unreachable objects retired by the sweep.
    pub freed_objects: usize,
    /// Logical heap bytes reclaimed (`allocated_before - allocated_after`).
    pub freed_bytes: usize,
    /// Unreachable objects conservatively preserved because they were marked
    /// `PINNED` or `MODULE_LITERAL`.
    pub skipped_pinned: usize,
    /// Reachable objects preserved untouched.
    pub reachable_preserved: usize,
}

impl InterpreterState {
    /// Run a complete, read-only shadow-marking pass across every VM root
    /// domain without freeing memory or modifying CBGR headers (T6606).
    pub fn shadow_mark(&self) -> ShadowMarkReport {
        self.shadow_mark_with(&ShadowMarkFilter::all())
    }

    /// Run a read-only shadow-marking pass restricted to the root domains
    /// enabled in `filter` (used for root-completeness negative controls).
    pub fn shadow_mark_with(&self, filter: &ShadowMarkFilter) -> ShadowMarkReport {
        let mut tracer = ShadowTracer::new(self);
        tracer.collect_roots(filter);
        tracer.drain_worklist();
        tracer.finish()
    }

    /// Opt-in non-moving safepoint collection prototype (T6606).
    ///
    /// Runs an exact 20-domain [`Self::shadow_mark`] at a synchronous VM
    /// safepoint and retires ONLY confirmed unreachable heap allocations that
    /// are neither `PINNED` nor `MODULE_LITERAL`. Every retired object goes
    /// through [`Heap::free`] so CBGR projections are revoked and stale
    /// references continue to fail closed with `UseAfterFree`.
    pub fn collect_unreachable_at_safepoint(&mut self) -> SafepointCollectionReport {
        let live_before = self.heap.object_count();
        let bytes_before = self.heap.allocated();
        let report = self.shadow_mark();

        let mut to_free: List<NonNull<ObjectHeader>> = List::new();
        let mut skipped_pinned = 0usize;

        for &addr in &report.unreachable_objects {
            let Some(ptr) = self.heap.get_live_header(addr) else {
                continue;
            };
            // SAFETY: exact live membership checked above at a synchronous safepoint.
            let flags = unsafe { ptr.as_ref().flags };
            if flags.contains(ObjectFlags::FREED) {
                continue;
            }
            if flags.contains(ObjectFlags::PINNED) || flags.contains(ObjectFlags::MODULE_LITERAL) {
                skipped_pinned += 1;
                continue;
            }
            to_free.push(ptr);
        }

        let mut freed_objects = 0usize;
        for ptr in to_free {
            // SAFETY: `ptr` was proven live and unreachable across all 20 VM
            // root domains, is neither PINNED nor MODULE_LITERAL, and is freed
            // once via `Heap::free` (revoking projections and marking FREED).
            if let Some(obj) = unsafe { super::heap::Object::from_raw(ptr.as_ptr()) } {
                unsafe { self.heap.free(obj) };
                freed_objects += 1;
            }
        }
        self.heap.record_collection();

        let live_after = self.heap.object_count();
        let bytes_after = self.heap.allocated();
        SafepointCollectionReport {
            live_before,
            live_after,
            freed_objects,
            freed_bytes: bytes_before.saturating_sub(bytes_after),
            skipped_pinned,
            reachable_preserved: report.reachable_objects.len(),
        }
    }

    /// Configure the opt-in safepoint collection object threshold (`0` disables, T6606).
    pub fn set_safepoint_gc_threshold(&mut self, threshold: usize) {
        self.safepoint_base_threshold = threshold;
        self.safepoint_next_threshold = threshold;
    }

    /// Periodic safepoint hook called from the dispatch poll window (T6606).
    /// Zero-cost when `safepoint_next_threshold == 0` (disabled by default).
    #[inline]
    pub(super) fn maybe_collect_at_safepoint(&mut self) {
        let next = self.safepoint_next_threshold;
        if next == 0 || self.heap.object_count() < next {
            return;
        }
        self.run_periodic_safepoint_sweep();
    }

    #[cold]
    #[inline(never)]
    fn run_periodic_safepoint_sweep(&mut self) {
        let report = self.collect_unreachable_at_safepoint();
        let base = self.safepoint_base_threshold;
        self.safepoint_next_threshold = report.live_after.saturating_mul(2).max(base);
        if env_safepoint_trace() {
            eprintln!(
                "[safepoint-gc] live_before={} live_after={} freed_objects={} freed_bytes={} skipped_pinned={} next_threshold={}",
                report.live_before,
                report.live_after,
                report.freed_objects,
                report.freed_bytes,
                report.skipped_pinned,
                self.safepoint_next_threshold,
            );
        }
    }
}

/// Read process-wide opt-in `VERUM_SAFEPOINT_GC_THRESHOLD` once (`0` = disabled).
pub(super) fn env_safepoint_threshold() -> usize {
    static THRESHOLD: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *THRESHOLD.get_or_init(|| {
        std::env::var("VERUM_SAFEPOINT_GC_THRESHOLD")
            .ok()
            .and_then(|v| v.trim().parse::<usize>().ok())
            .unwrap_or(0)
    })
}

fn env_safepoint_trace() -> bool {
    static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *TRACE.get_or_init(|| {
        std::env::var("VERUM_SAFEPOINT_GC_TRACE")
            .ok()
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    })
}
