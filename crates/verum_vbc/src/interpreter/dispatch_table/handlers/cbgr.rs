//! CBGR (Capability-Based Generational References) instruction handlers for VBC interpreter.

use super::bytecode_io::read_u8;
use crate::interpreter::{autodiff::TensorId, autodiff_record};
use super::super::super::error::{CbgrFailure, CbgrTarget, CbgrViolationKind, InterpreterError, InterpreterResult};
use super::super::super::heap;
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::bytecode_io::*;
use super::envelope::dispatch_enveloped;
use super::cbgr_helpers::{
    CBGR_NO_CHECK_GENERATION, EPOCH_WINDOW_SIZE, decode_cbgr_ref, encode_cbgr_ref,
    encode_cbgr_ref_mut, is_cbgr_ref, is_cbgr_ref_mutable, regref_generation_matches,
    strip_cbgr_ref_mutability, validate_cbgr_generation, validate_epoch_window,
};
use crate::instruction::{CbgrSubOpcode, Opcode, Reg};
use super::ffi_extended::{AllocatingOperation, AllocationFailure, cbgr_header_generation_epoch, cbgr_legacy_alloc, cbgr_legacy_allocate, cbgr_user_allocate, cbgr_user_deallocate, cbgr_user_realloc, make_alloc_err, MAX_FFI_ALLOCATION_SIZE, value_as_addr};
use crate::types::TypeId;
use crate::value::{Capabilities, FatRef, Value};
use verum_common::Maybe;
use verum_common::cbgr::caps;

/// Volatile-zero an initialized byte extent.
///
/// # Safety
/// For a nonzero length, the caller owns this many writable bytes at `data`.
pub(super) unsafe fn zero_volatile(data: *mut u8, len: usize) {
    for offset in 0..len {
        // SAFETY: offset is within the caller-provided extent.
        unsafe { data.add(offset).write_volatile(0); }
    }
}

// ============================================================================
// CBGR Reference Operations
// ============================================================================

/// Check if requested capabilities are compatible with mutability.
///
/// Each capability bit has different mutability requirements:
/// - READ/DELEGATE/NO_ESCAPE: always available
/// - WRITE/MUTABLE: requires is_mut
/// - EXECUTE: requires is_mut (function pointers need mutable access)
/// - REVOKE: requires is_mut (only owners can revoke)
/// - BORROWED: true when !is_mut
#[inline(always)]
fn check_capabilities_for_mutability(cap_mask: u32, is_mut: bool) -> bool {
    // Check each requested capability bit
    if (cap_mask & caps::WRITE) != 0 && !is_mut {
        return false;
    }
    if (cap_mask & caps::MUTABLE) != 0 && !is_mut {
        return false;
    }
    if (cap_mask & caps::REVOKE) != 0 && !is_mut {
        return false;
    }
    // BORROWED bit is set for immutable refs - check if they want BORROWED on mutable ref
    if (cap_mask & caps::BORROWED) != 0 && is_mut {
        // Actually, BORROWED means "non-owning" - mutable refs CAN be borrowed
        // This check might be too strict; let's allow it
    }
    // READ, DELEGATE, NO_ESCAPE, EXECUTE are always available
    true
}

/// Ref (0x70) - Create immutable reference (Tier 0 - full validation).
///
/// For interpreter mode, an immutable reference stores the absolute register index
/// and current CBGR generation of the referenced variable. On dereference, the
/// generation is validated to detect use-after-free.
pub(in super::super) fn handle_ref_create(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    // A reborrow still executes a Ref, even when it reuses a data pointer.
    // These counters are observable via GetStats without instruction profiling.
    let refs = &mut state.stats.cbgr_stats.tier0_refs;
    *refs = refs.wrapping_add(1);

    // Check if this RefCreate follows a CBGR data deref. If so, the Deref already
    // read the stored Value and we need to create a pointer reference back to the
    // original CBGR data location (for patterns like `&*value` which should yield
    // a raw pointer to the data, not a register-based reference).
    if let Some((deref_dst_reg, data_ptr_addr)) = state.cbgr_deref_source.take()
        && src.0 == deref_dst_reg
    {
        // Source register matches the Deref destination - restore the CBGR pointer
        // Record creation epoch for this pointer-based reference so .epoch()
        // returns the reference creation time, not the allocation time.
        state
            .cbgr_ref_creation_epoch
            .insert(data_ptr_addr, state.heap.epoch());
        // RefCreate (0x70) creates immutable references, so remove from mutable set.
        // This implements capability downgrade: &*mut_ref yields an immutable ref.
        state.cbgr_mutable_ptrs.remove(&data_ptr_addr);
        state.set_reg(dst, Value::from_ptr(data_ptr_addr as *mut u8));
        return Ok(DispatchResult::Continue);
    }

    // Always create a CBGR register reference.
    // This ensures consistent behavior with RefMut and enables proper
    // dereference semantics for all value types including structs.
    state.set_reg(dst, register_loan(state, src));
    Ok(DispatchResult::Continue)
}

#[inline]
pub(super) fn register_loan(state: &InterpreterState, src: Reg) -> Value {
    let abs_index = state.registers.physical_slot(state.reg_base() + u32::from(src.0));
    encode_cbgr_ref(abs_index, state.registers.get_generation(abs_index))
}

/// RefMut (0x71) - Create mutable reference (Tier 0 - full validation).
///
/// Stores the absolute register index and CBGR generation so that DerefMut
/// can validate the reference before writing back to the original variable.
/// Encodes the mutability bit so epoch_caps/can_write can detect mutable refs.
///
/// IMPORTANT: Always creates a CBGR register reference, even for pointer-valued
/// variables (structs). This ensures DerefMut can update the register value,
/// not just write to the heap memory the pointer points to.
pub(in super::super) fn handle_ref_mut(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    super::memory_collections::Locals::borrowing_builder(state, src);
    // RefMut, RefLocal and RefObj all arrive here, including pass-throughs.
    let refs = &mut state.stats.cbgr_stats.tier0_refs;
    *refs = refs.wrapping_add(1);

    // Handle CBGR deref-source pattern: `&mut *value` creates a pointer-based
    // mutable reference back to the original heap data location.
    if let Some((deref_dst_reg, data_ptr_addr)) = state.cbgr_deref_source.take()
        && src.0 == deref_dst_reg
    {
        state
            .cbgr_ref_creation_epoch
            .insert(data_ptr_addr, state.heap.epoch());
        state.set_reg(dst, Value::from_ptr(data_ptr_addr as *mut u8));
        state.cbgr_mutable_ptrs.insert(data_ptr_addr);
        return Ok(DispatchResult::Continue);
    }

    // Check if the source register already contains a CBGR mutable reference.
    // This happens in nested method calls where an outer method with `&mut self`
    // calls another method on `self` that also takes `&mut self`. The codegen
    // emits RefMut for the inner call, but `self` is already a CBGR reference.
    // In this case, we pass through the existing reference directly instead of
    // creating a reference-to-reference which would cause NullPointer errors.
    let src_val = state.get_reg(src);
    if is_cbgr_ref(&src_val) && is_cbgr_ref_mutable(src_val) {
        // Source is already a mutable CBGR reference - pass it through directly
        state.set_reg(dst, src_val);
        return Ok(DispatchResult::Continue);
    }

    // Always create a CBGR register reference for RefMut.
    // This ensures that DerefMut will update the register value, which is
    // essential for struct assignment: `*ref = new_struct` must update the
    // register containing the struct pointer, not write into the struct's memory.
    //

    // Previous behavior passed pointers through directly, which broke
    // full struct assignment through mutable references.
    let abs_index = state.registers.physical_slot(state.reg_base() + u32::from(src.0));
    let generation = state.registers.get_generation(abs_index);
    state.set_reg(dst, encode_cbgr_ref_mut(abs_index, generation));
    Ok(DispatchResult::Continue)
}

/// Whole-value `Shared<T>` cell accessor (SHARED-STRONGCOUNT / T0374).
///
/// If `base_ptr` is a live `Shared<T>` carrier, return the address of its
/// inner value cell (slot1) — the SAME cell that `*shared` reads, so the
/// Deref read side and the DerefMut write side operate on ONE location and
/// can never drift. Returns `None` for any non-Shared pointer.
///
/// This is the WHOLE-VALUE twin of `memory_collections::shared_carrier_inner`,
/// and deliberately NOT the same helper: that one FOLLOWS slot1's pointer to
/// the inner OBJECT so a subsequent field offset (`shared.field`) lands inside
/// the inner `T`; this one hands back slot1's ADDRESS so a whole-value read
/// (`*shared`) / write (`*shared = X`) touches the cell itself. Reusing the
/// field-access helper here would target the inner object's header (or, for an
/// immediate inner `T`, the carrier header) — both wrong for a whole write.
///
/// Only an exact live heap-object base can carry a Shared header. CBGR
/// cells and interior Value slots address payload data instead; their bits
/// can coincide with `TypeId::SHARED` without granting header authority.
///
/// Shared layout, MEASURED 2026-09-06 and not the one this comment carried
/// until T1202: the CARRIER object is `[ObjectHeader][ptr][generation][epoch]`
/// — 24 bytes, three slots, the same for a one-field and an eight-field `T` —
/// and `ptr` is an Int-tagged bridge address whose 24-byte extent holds
/// `[strong_count][weak_count][value]`.  The value is TWO hops away, never
/// one.
///
/// `shared_inner_cell_result` names WHICH rung of the ladder declined; the
/// `Option` wrapper below is what every call site uses.  A bare `None` was
/// read for a full session as "the peel is wrong", when the ladder was in
/// fact refusing a FREED extent — a reason costs one `&'static str` and
/// settles that question at the trace instead of at a rebuild.
fn shared_inner_cell(state: &InterpreterState, base_ptr: *mut u8) -> Option<*mut Value> {
    shared_inner_cell_result(state, base_ptr).ok()
}

/// Describe a heap object's data slots — the header's own recorded size and
/// every slot's raw word beside its tag.
///
/// TRACE ONLY, and it belongs to BOTH arms.  Until now only the arm that
/// SUCCEEDED described its object, so the one interesting failure in a
/// 78-read run — the read that panics — printed no bytes at all, and the
/// reason had to be inferred from the arm's name.  A description that exists
/// only on the success path documents the case nobody needs documented.
///
/// RAW BITS AS WELL AS THE TAG: a tag is an INTERPRETATION, and a
/// `cbgr_allocate` block is packed storage that was never NaN-boxed.
pub(super) fn dump_object_slots_pub(base_ptr: *const u8) -> String {
    dump_object_slots(base_ptr)
}

fn dump_object_slots(base_ptr: *const u8) -> String {
    // SAFETY: callers establish alignment; every VBC heap object opens with
    // an ObjectHeader, and `ref_or_stub` tolerates one that does not.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(base_ptr as *mut u8) };
    let slots = header.size as usize / std::mem::size_of::<Value>();
    let data = unsafe { base_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
    // THE OBJECT'S OWN ADDRESS FIRST.  Without it a dump cannot tell
    // "this slot changed" from "this is a different object" — two readings
    // that need opposite fixes, and the trace has been silent on which for
    // its whole life.
    let mut dump = format!("obj={:p} size={}B slots={}", base_ptr, header.size, slots);
    for i in 0..slots.min(8) {
        // SAFETY: `i < slots`, the header's own count of Value-sized slots.
        let v = unsafe { *data.add(i) };
        dump.push_str(&format!(
            " [{}]raw=0x{:016x} tag={:?}{}",
            i,
            v.bits(),
            v.tag(),
            if v.is_ptr() { "/ptr" } else { "" },
        ));
    }
    dump
}

thread_local! {
    /// Every `Shared` carrier this run has observed: address -> slot-0 word.
    ///
    /// TRACE ONLY.  The single-slot version of this watched ONE carrier and
    /// reported nothing, which I read as "no carrier changed" — it was silent
    /// about the object it was not watching, and that object is the one that
    /// changes.  A watchpoint's silence is evidence only over its own domain,
    /// so the domain is now every carrier seen.
    static SHARED_WATCH: std::cell::RefCell<std::collections::BTreeMap<usize, u64>> =
        const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
}

/// Record (or re-record) a carrier's slot-0 word.
pub(super) fn shared_watch_arm(base_ptr: *const u8) {
    // SAFETY: the caller established this object and its data area.
    let slot0 = unsafe { *(base_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) };
    SHARED_WATCH.with(|w| {
        w.borrow_mut().insert(base_ptr as usize, slot0.bits());
    });
}

/// Re-read every recorded carrier and report the ones that changed, naming
/// where execution is now.
pub(in crate::interpreter) fn shared_watch_check(site: &str) {
    SHARED_WATCH.with(|w| {
        let mut w = w.borrow_mut();
        let mut changed: Vec<(usize, u64, u64)> = Vec::new();
        for (&addr, &was) in w.iter() {
            // SAFETY: the address was a live heap object when recorded, and
            // this runs only under the trace flag.
            let now = unsafe {
                *((addr as *const u8).add(heap::OBJECT_HEADER_SIZE) as *const Value)
            }
            .bits();
            if now != was {
                changed.push((addr, was, now));
            }
        }
        for (addr, was, now) in changed {
            eprintln!(
                "[watch] carrier {:#x} slot0 0x{:016x} -> 0x{:016x} (delta {}) at {}",
                addr,
                was,
                now,
                (now as i64).wrapping_sub(was as i64),
                site,
            );
            w.insert(addr, now);
        }
    });
}

pub(super) fn shared_inner_cell_result(
    state: &InterpreterState,
    base_ptr: *mut u8,
) -> Result<*mut Value, &'static str> {
    // **SHARED-IS-TWO-HOPS-1 (T1202).**  A `Shared<T>` is TWO objects and
    // this used to read one hop into the first:
    //
    //     Shared { ptr, generation, epoch }      a heap object, ObjectHeader,
    //                                            TypeId::SHARED, NaN-boxed
    //     SharedInner { strong_count,            a BRIDGE EXTENT of 24 bytes,
    //                   weak_count, value }      holding NaN-boxed Values
    //
    // `.add(1)` landed on `generation`, so a field read through a `Shared`
    // answered `1` for a record holding 9999, and any field past the first
    // walked off the end into a null.
    //
    // MEASURED, not inferred (`VERUM_TRACE_DEREF=1`):
    //
    //     Shared slots  [0]=0x7ff9…c525a0 an Int-tagged ADDRESS
    //                   [1]=0x7ff9…0001   generation
    //                   [2]=0x7ff9…0002   epoch
    //     slot0 addr    in_cbgr_allocations=false
    //                   bridge_extent_room=Some(24)   <- a bridge extent
    //     extent words  +0 =0x7ff9…0001   strong_count
    //                   +8 =0x7ff9…0000   weak_count
    //                   +16=0x7ff8…53120  value — tag 0x7ff8, a POINTER
    //
    // The extent's contents are NaN boxes because `bridge_flat_store`
    // MEMCPYS a record's data section rather than encoding it; T0108's
    // "never a NaN box" is about the SCALAR write arm, which is a different
    // path.  Both statements are true.
    //
    // THE OFFSET COMES FROM THE DECLARATION — `value` is `SharedInner`'s
    // third field — and T0393 measured the AOT side reaching it at
    // `load(ptr+16)`, the same place from a different tier.  THE BOUND comes
    // from the interpreter's own extent index, so a short or absent block
    // yields `None` rather than a read past the end.
    //
    // DELIBERATELY ONLY THIS PEEL.  `memory_collections::shared_carrier_inner`
    // holds the same knowledge and is NOT touched here: read in execution
    // order, its firings all land during `Shared.new`, never between the
    // `Deref` and the `GetF` of a field read.  An earlier attempt changed
    // both, moved the construction path, and regressed `s.deref()` — so the
    // two peels are fixed one at a time, each against its own measurement.
    // SAFETY: shared_extent_base checks the complete allocation through the payload slot.
    Ok(unsafe { shared_extent_base(state, base_ptr)?.add(crate::shared_payload::VALUE_SLOT) })
}

/// The base of a `Shared` carrier's `SharedInner` extent — slot 0 is
/// `strong_count`, slot 1 `weak_count`, slot 2 the value.
///
/// ONE PLACE WHERE THE TWO HOPS LIVE.  The read leg wants slot 2 and the
/// drop leg wants slot 0; before this they were separate code, and the drop
/// leg was still writing to the CARRIER under the retired
/// `[refcount:i64][value]` layout while the read leg had moved on.  A layout
/// that two legs each know separately is a layout that rots in one of them,
/// and it did: T1205's whole symptom was `ptr` decremented to `ptr - 1`.
fn shared_extent_base(
    state: &InterpreterState,
    base_ptr: *mut u8,
) -> Result<*mut Value, &'static str> {
    if base_ptr.is_null() {
        return Err("base is null");
    }
    // A CBGR `Heap<T>` cell is not a Shared carrier; its data pointer is not
    // an ObjectHeader, so never read a SHARED type_id out of it.
    let is_cbgr_cell = state.cbgr_allocations.contains(
        &(base_ptr as usize)
            .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
    );
    if is_cbgr_cell {
        return Err("base is a CBGR Heap cell, not a Shared carrier");
    }
    if !(base_ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
        return Err("base is misaligned for an ObjectHeader");
    }
    // A pointer-tagged reference may name an interior Value, including the
    // final slot of an allocation. Its value bits cannot establish a header
    // or authorize the following Shared.ptr read (T1752).
    if !state.heap.contains(base_ptr.cast::<heap::ObjectHeader>()) {
        return Err("base is not a live heap-object header");
    }
    // SAFETY: exact heap membership establishes a live, aligned ObjectHeader.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(base_ptr) };
    if header.type_id != TypeId::SHARED {
        return Err("carrier type_id is not SHARED");
    }
    if !header.is_valid() {
        return Err("carrier header is invalid");
    }
    // Only slot 0 is read from the carrier; the inner three-slot extent is
    // validated separately. Do not require unused generation/epoch fields.
    if (header.size as usize) < std::mem::size_of::<Value>() {
        return Err("carrier is shorter than its pointer field");
    }
    // Hop 1: the `ptr` field.  `cbgr_alloc` returns an INT-tagged address
    // (T0108) — which is also why `is_ptr()` on this slot says false.
    // SAFETY: exact heap ownership, a valid SHARED header and one complete
    // payload Value were established by the checks above.
    let carrier = unsafe { *(base_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) };
    let addr = (carrier.bits() & crate::value::PAYLOAD_MASK) as usize;
    if addr == 0 {
        return Err("carrier slot holds address 0");
    }
    if addr % std::mem::align_of::<Value>() != 0 {
        return Err("carrier slot address is misaligned for a Value");
    }
    // Hop 2: into the extent, bounded by the interpreter's own record of it.
    //
    // THIS RUNG DISTINGUISHES A WRONG PEEL FROM A DEAD EXTENT.  The index is
    // the interpreter's record of what it handed out and what it took back;
    // an address that WAS in it and is no longer means the block was freed
    // while a carrier still pointed at it, which is a lifetime defect
    // upstream and not a mis-indexed read here.
    let Some(room) = bridge_extent_room(state, addr) else {
        return Err("extent is not live (absent from cbgr_bridge_extents) — freed under a live carrier");
    };
    if room < (crate::shared_payload::VALUE_SLOT + 1) * std::mem::size_of::<Value>() {
        return Err("extent is shorter than the three slots SharedInner declares");
    }
    // SAFETY: the extent proves three readable `Value` slots.
    Ok(addr as *mut Value)
}

/// Width of one packed scalar slot in a bridge allocation, in bytes.
///
/// `ptr_read<T>` / `ptr_write<T>` reach Tier 0 through ONE baked, fully
/// type-erased body (`core.intrinsics.memory.ptr_read` carries
/// `type_params = 0` in the archive and lowers to a single `Deref`), so `T`
/// is not recoverable at the instruction — 8 is the only width the opcode
/// can honestly name, and it is the width the AOT `Deref`/`DerefMut`
/// lowering uses for the same call.  Narrower typed access has its own
/// opcodes (`DerefRaw` / `DerefMutRaw` carry an explicit `size`).
const BRIDGE_SLOT_BYTES: usize = 8;

/// T0108 — resolve a raw address to a slot inside a live **bridge
/// allocation**, the packed byte block `cbgr_allocate` hands to Verum code.
///
/// One `*const T` fronts two physically different layouts: a packed bridge
/// buffer (raw bytes, shared verbatim with FFI and with AOT) and an array of
/// 8-byte NaN-boxed `Value` slots (List / slice backings).  They are not
/// distinguishable from the static type, so provenance is decided here, at
/// runtime, from the allocation index.
///
/// Returns `Ok(None)` when `addr` is not inside any live bridge payload —
/// the caller then keeps its existing behaviour for that value.  An address
/// that IS inside one but has fewer than [`BRIDGE_SLOT_BYTES`] bytes left is
/// an out-of-bounds access and reports rather than silently truncating.
fn bridge_scalar_slot(
    state: &InterpreterState,
    addr: usize,
    op: &'static str,
) -> InterpreterResult<Option<*mut u64>> {
    let Some((user, len)) = bridge_extent(state, addr) else {
        return Ok(None);
    };
    let offset = addr - user;
    if len - offset < BRIDGE_SLOT_BYTES {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "{op}: {BRIDGE_SLOT_BYTES}-byte access at offset {offset} of a \
                 {len}-byte bridge allocation reads past its end",
            ),
        });
    }
    Ok(Some(addr as *mut u64))
}

/// Remaining capacity of the live bridge allocation that contains `addr`.
///
/// Sibling of [`bridge_scalar_slot`] for WHOLE-RECORD access: the scalar
/// form demands 8 readable bytes, a record needs as many as its object
/// header says it occupies, so the caller must see the room rather than
/// a fixed-width slot.
///
/// `None` when `addr` lies in no live bridge payload — the same
/// "provenance from the allocation index" answer, and the ONE fact that
/// distinguishes the two physical layouts a `&unsafe T` can front
/// (T0108, T0705).
#[inline]
pub(super) fn bridge_extent_room(
    state: &InterpreterState,
    addr: usize,
) -> Option<usize> {
    if state.cbgr_bridge_extents.is_empty() {
        return None;
    }
    let (user, len) = bridge_extent(state, addr)?;
    Some(len - (addr - user))
}

/// Physical bounds only. A retired allocation remains present until guards
/// have drained and the allocator can release it.
#[inline]
pub(super) fn bridge_extent(state: &InterpreterState, addr: usize) -> Option<(usize, usize)> {
    if state.cbgr_bridge_extents.is_empty() {
        return None;
    }
    state.cbgr_bridge_extents.containing(addr)
}

/// An address outside the bridge may have a managed owner. A retired
/// bridge allocation must instead fail before a new ticket can be issued.
/// Look up the header at the base even when a sequence starts inside it.
/// Registered foreign extents have no CBGR header and retain their bounds.
pub(super) fn bridge_projection_extent(
    state: &InterpreterState,
    addr: usize,
) -> InterpreterResult<Option<(usize, usize)>> {
    let Some((base, len)) = bridge_extent(state, addr) else {
        return Ok(None);
    };
    if super::ffi_extended::cbgr_user_header_generation(state, base as i64)
        .is_some_and(|(generation, _)| generation == verum_common::cbgr::GEN_UNALLOCATED)
    {
        return Err(InterpreterError::InvalidOperand {
            message: "cannot borrow a retired bridge allocation".into(),
        });
    }
    Ok(Some((base, len)))
}

/// Why [`bridge_extent_room`] answered `None` — TRACE ONLY.
///
/// Its `None` covers two situations that need opposite fixes: the address
/// belongs to no registered block at all (an allocator that never told the
/// index about itself), or it belongs to one and has walked off the end (a
/// stride or index computed wrong). A caller that reports only "not a live
/// extent" cannot say which, and on T1196 that single word carried an
/// entire investigation in the wrong direction.
pub(super) fn bridge_extent_miss(state: &InterpreterState, addr: usize) -> String {
    match state.cbgr_bridge_extents.entries().range(..=addr).next_back() {
        None => "no registered block at or below this address".to_string(),
        Some((&user, &len)) => {
            let offset = addr.wrapping_sub(user);
            if offset < len {
                format!("inside block base={:#x} len={} offset={}", user, len, offset)
            } else if offset <= len.saturating_mul(4) {
                // Close enough that the block plausibly IS this address's
                // own, overrun by a wrong stride or index.
                format!(
                    "just past its block: base={:#x} len={} offset={}",
                    user, len, offset
                )
            } else {
                // NEAREST-BELOW IS NOT "BELONGS TO".  `range(..=addr)` finds
                // whatever block happens to sit lowest in the address space,
                // which for an unregistered address is an unrelated stranger.
                // The first version of this message called that "walked off
                // the end" and asserted a relationship the numbers deny — it
                // reported a 24-byte block 200 MB below as this address's
                // own, and read as a stride defect.
                format!(
                    "NO block contains it; nearest below is unrelated (base={:#x} len={} offset={} — {}x the block)",
                    user,
                    len,
                    offset,
                    offset / len.max(1)
                )
            }
        }
    }
}

/// The raw 8-byte pattern a scalar `Value` occupies in packed memory.
///
/// Bridge allocations are byte-addressable storage shared with `memcpy` /
/// `memset` / `load_byte` and with AOT-compiled code, so a scalar is stored
/// FLAT — `42` occupies the bytes of `42`, not the bytes of its NaN box.
/// That is what makes a Tier-0 `ptr_write` byte-observable through the
/// `mem_raw` intrinsics and byte-identical to the AOT store.
///
/// `None` for a non-scalar (heap object, `Text`, reference, boxed carrier):
/// its NaN box is a tagged pointer into interpreter-private storage, and the
/// flat/boxed ambiguity is not decidable on the way back out — `i64::MAX`
/// stored flat has the same bit pattern as a NaN-boxed header.  The caller
/// reports instead of storing something it could not read back.
///
/// `Int128` is `None` for the same reason in the other direction: 128 bits
/// do not fit a [`BRIDGE_SLOT_BYTES`] slot, and narrowing to the low 64
/// would be a silent half-store.
fn packed_scalar_bits(value: Value) -> Option<u64> {
    if value.is_boxed_i128() {
        None
    } else if value.is_int() {
        Some(value.as_i64() as u64)
    } else if value.is_float() {
        Some(value.as_f64().to_bits())
    } else if value.is_bool() {
        Some(value.as_bool() as u64)
    } else if value.is_unit() || value.is_nil() {
        Some(0)
    } else {
        None
    }
}

/// T0108 — the bridge slot an Int-tagged reference value addresses, if any.
///
/// Shared by the `Deref` and `DerefMut` arms so read and write agree
/// exactly on which values count as bridge addresses.  Only an Int-tagged
/// value is considered: CBGR register-refs are Int-tagged too but are
/// recognised earlier by `is_cbgr_ref`, and every other tag (pointer,
/// ThinRef, FatRef, nil) has its own arm above.  A non-positive payload is
/// not an address, so it never reaches the index.
fn int_tagged_bridge_slot(
    state: &InterpreterState,
    ref_val: Value,
    op: &'static str,
) -> InterpreterResult<Option<*mut u64>> {
    if !ref_val.is_int() {
        return Ok(None);
    }
    let addr = ref_val.as_i64();
    if addr <= 0 {
        return Ok(None);
    }
    bridge_scalar_slot(state, addr as usize, op)
}

/// Deref (0x72) - Dereference with CBGR validation (Tier 0).
///
/// Reads the value at the absolute register index stored in the reference.
/// For Tier 0 references, validates the CBGR generation to detect use-after-free.
pub(in super::super) fn handle_deref(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let ref_val = state.get_reg(src);
    super::memory_collections::Locals::observe_detach_address(state, ref_val);
    load_referent_into(state, dst, ref_val, true)
}

pub(super) fn load_referent_into(
    state: &mut InterpreterState,
    dst: Reg,
    ref_val: Value,
    allow_reborrow: bool,
) -> InterpreterResult<DispatchResult> {
    if state.grad_recording && !is_cbgr_ref(&ref_val) {
        autodiff_record::clear_register(state, dst);
    }
    if state.config.count_instructions {
        state.stats.cbgr_stats.tier0_derefs += 1;
    }

    // **VERUM_TRACE_DEREF=1** — which ARM of this function answered, and
    // what it was given.  This file had no trace at all, and it decides a
    // question that has now cost two tasks: `Deref` fronts a CBGR
    // reference, a bridge address, a heap object and a `Shared` carrier,
    // and the arms are told apart by inspecting the value.  When the
    // answer is wrong the only visible evidence is a wrong number far
    // downstream — T1202's `s.a` reading 1 where the value holds 4242.
    //
    // It prints the discriminators the arms actually branch on, not a
    // summary of them, so a reader can see WHICH test decided rather than
    // re-deriving it.  Filter-free (`=1`) because the interesting runs are
    // small probes; a whole-programme run is expected to flood.
    let trace_deref = crate::interpreter::env_flags::is_set(
        crate::interpreter::env_flags::Flag::TraceDeref,
    );
    if trace_deref {
        let kind = if ref_val.is_thin_ref() {
            "thin_ref"
        } else if ref_val.is_fat_ref() {
            "fat_ref"
        } else if ref_val.is_ptr() && !ref_val.is_nil() {
            "ptr"
        } else if is_cbgr_ref(&ref_val) {
            "cbgr_ref"
        } else {
            "other"
        };
        let tid = if ref_val.is_ptr() && !ref_val.is_nil() {
            let bp = ref_val.as_ptr::<u8>();
            if bp.is_null() {
                None
            } else if (bp as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
                // SAFETY: alignment checked; every VBC heap object opens
                // with an ObjectHeader.  `ref_or_stub` is the same reader
                // `shared_inner_cell` uses two arms down.
                Some(unsafe { heap::ObjectHeader::ref_or_stub(bp) }.type_id)
            } else {
                None
            }
        } else {
            None
        };
        eprintln!(
            "[deref] kind={} tag={:?} type_id={:?} shared_cell={}",
            kind,
            ref_val.tag(),
            tid,
            if ref_val.is_ptr() && !ref_val.is_nil() {
                shared_inner_cell(state, ref_val.as_ptr::<u8>()).is_some()
            } else {
                false
            },
        );
    }

    if ref_val.is_projected_slot() {
        let value = if state.heap.projection_len(ref_val)?.is_some() {
            ref_val
        } else {
            state.heap.read_projected_element(ref_val)?
        };
        state.set_reg(dst, value);
        if state.hessian_input.is_some() {super::super::super::autodiff_record::clear_register(state,dst);}
        if state.hessian_input.is_some() && value.try_as_f64().is_some() {
            if let Some((address, _)) = state.heap.projection_storage(ref_val, crate::value::Capabilities::READ)? {
                super::list_storage::bind_hessian_address(state,dst,address,value)?;
            }
        }
        return Ok(DispatchResult::Continue);
    }

    // Handle ThinRef values (CBGR references stored in global table)
    if ref_val.is_thin_ref() {
        let thin_ref = state.heap.thin_ref(ref_val)?;
        if !thin_ref.is_null() {
            // Read Value from the memory location
            let value = unsafe { *(thin_ref.ptr as *const Value) };
            state.set_reg(dst, value);
        } else {
            state.set_reg(dst, Value::nil());
        }
        return Ok(DispatchResult::Continue);
    }

    // A FatRef denotes the whole sequence. Keep its length, physical format
    // and read authority for the subsequent index or declared value copy.
    if ref_val.is_fat_ref() {
        let view = ref_val.try_as_fat_ref().ok_or_else(|| InterpreterError::InvalidOperand {
            message: "invalid sequence reference".into(),
        })?;
        state.heap.readable_slice_access(view)?;
        if view.is_null() && view.len() != 0 { return Err(InterpreterError::NullPointer); }
        state.set_reg(dst, ref_val);
        return Ok(DispatchResult::Continue);
    }

    if ref_val.is_ptr() && !ref_val.is_nil() {
        let base_ptr = ref_val.as_ptr::<u8>();
        if !base_ptr.is_null() {
            let ptr_addr = base_ptr as usize;
            // 32-byte AllocationHeader sits immediately before the data payload —
            // see `verum_common::layout::ALLOCATION_HEADER_SIZE`.
            let header_addr = ptr_addr
                .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
            if state.cbgr_allocations.contains(&header_addr) {
                // CBGR data pointer: check if allocation has been freed.
                // Field offsets sourced from
                // `verum_common::layout::ALLOCATION_HEADER_*_OFFSET`;
                // the FREED bit lives in the canonical `flags::FREED`
                // constant (`verum_common::cbgr::flags::FREED`).
                let flags = unsafe {
                    *((header_addr + verum_common::layout::ALLOCATION_HEADER_FLAGS_OFFSET as usize)
                        as *const u32)
                };
                if flags & verum_common::cbgr::flags::FREED != 0 {
                    return Err(InterpreterError::CbgrPanic {
                        failure: CbgrFailure { kind: CbgrViolationKind::UseAfterFree,
                            target: CbgrTarget::Address(ptr_addr), expected: None, actual: None },
                        message: "CBGR use-after-free detected".to_string(),
                    });
                }
                // Read the stored Value from memory.
                // Track source so a subsequent RefCreate can create a pointer
                // reference back to this location instead of a register ref.
                let value = unsafe { *(base_ptr as *const Value) };
                state.cbgr_deref_source = allow_reborrow.then_some((dst.0, ptr_addr));
                state.set_reg(dst, value);
            } else if bridge_extent_room(state, ptr_addr).is_some() {
                // BRIDGE MEMORY IS DATA (T0705/T0384). An address inside
                // a live bridge block names a `Value` slot, so `*p` READS
                // it. The identity arm below is for a CBGR base pointer —
                // an allocation header, where `*p` means "the struct
                // itself" — and answering that here handed `*s.get()` the
                // raw address, which the display then rendered by reading
                // it as an object header: `<object type_id=42>`, where 42
                // is the stored value itself.
                // SAFETY: the extent proves a readable `Value` at `ptr`.
                let value = unsafe { *(ptr_addr as *const Value) };
                state.set_reg(dst, value);
            } else if state.cbgr_allocations.contains(&ptr_addr) {
                // CBGR base pointer (AllocationHeader): identity deref for struct access
                state.set_reg(dst, ref_val);
            } else if state.cbgr_mutable_ptrs.contains(&ptr_addr) {
                // Variant field pointer (from GetVariantDataRef): read the Value from memory.
                // This enables ref/ref mut pattern bindings to work correctly.
                let value = unsafe { *(base_ptr as *const Value) };
                state.set_reg(dst, value);
            } else {
                // **SHARED-STRONGCOUNT-1 (deref leg)** — `*shared`
                // dereferences to the inner T.  The runtime Shared repr
                // is `[ObjectHeader(SHARED)][refcount][value]`; without
                // this arm the identity-deref below handed the Shared
                // OBJECT to consumers (an f-string then dispatched
                // `Shared.fmt` and panicked "method not found").
                // ONE whole-value Shared authority with the DerefMut write
                // side (T0374): both read/write slot1 via `shared_inner_cell`.
                if let Some(slot1) = shared_inner_cell(state, base_ptr) {
                    // SAFETY: `slot1` addresses the initialized inner Value
                    // cell of a live Shared carrier (guaranteed by the helper).
                    let inner = unsafe { *slot1 };
                    if trace_deref {
                        // DESCRIBE THE OBJECT, do not guess an index into it.
                        // Three indices have been tried against this carrier
                        // and all three were wrong (T1202): slot 1 gives the
                        // refcount-shaped `1`, the last slot gives `2`, and
                        // the wrapped value is in neither.  An index is a
                        // guess until the object has a description, so this
                        // prints the header's own recorded size and EVERY
                        // slot, which is the thing nobody had.
                        let dump = dump_object_slots(base_ptr);
                        eprintln!(
                            "[deref]   arm=shared_peel chosen_tag={:?} chosen_is_ptr={} {}",
                            inner.tag(),
                            inner.is_ptr(),
                            dump,
                        );
                        // WHAT DOES THE INTERPRETER ITSELF KNOW about the
                        // address in slot 0?  For a `Shared` that slot is
                        // `ptr`, an Int-tagged `cbgr_alloc` address, and the
                        // whole open question on T1202 is what lives there.
                        //
                        // These three tables are the interpreter's OWN record
                        // of every address it handed out — the same ones
                        // `handle_deref`'s arms branch on above.  Asking them
                        // is a measurement; reading bytes at a guessed offset
                        // is not, and two such guesses have already been
                        // reverted here.
        {
                            // SAFETY: a SHARED carrier always has a data area;
                            // `dump_object_slots` above printed it.
                            let p0 = unsafe {
                                *(base_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value)
                            };
                            let addr = (p0.bits() & 0x0000_ffff_ffff_ffff) as usize;
                            eprintln!(
                                "[deref]   slot0 addr=0x{:x} in_cbgr_allocations={} \
                                 bridge_extent_room={:?} in_mutable_ptrs={} \
                                 header_addr_in_allocations={}",
                                addr,
                                state.cbgr_allocations.contains(&addr),
                                bridge_extent_room(state, addr),
                                state.cbgr_mutable_ptrs.contains(&addr),
                                state.cbgr_allocations.contains(&addr.wrapping_sub(
                                    verum_common::layout::ALLOCATION_HEADER_SIZE as usize,
                                )),
                            );
                        }
                    }
                    state.set_reg(dst, inner);
                    return Ok(DispatchResult::Continue);
                }
                if trace_deref {
                    shared_watch_check("deref/identity");
                    eprintln!(
                        "[deref]   arm=identity (shared_inner_cell declined: {}) {}",
                        shared_inner_cell_result(state, base_ptr).unwrap_err(),
                        dump_object_slots(base_ptr),
                    );
                }
                // Regular heap object dereference: identity deref (return pointer as-is).
                // Sum type variants and other heap objects should NOT be automatically unwrapped.
                // The pattern matching (IsVar, GetVariantData) handles variant extraction.
                // Heap<T> wrappers are handled explicitly by codegen via GetVariantData.
                //

                // Previous bug: automatically unwrapping single-field variants broke sum types
                // like IpAddr where V4(Ipv4Addr) and V6(Ipv6Addr) both have field_count=1.
                // This caused `match *self` to receive the inner type instead of the variant.
                state.set_reg(dst, ref_val);
            }
        } else {
            state.set_reg(dst, Value::nil());
        }
    } else if is_cbgr_ref(&ref_val) {
        // Register-based reference: decode abs_index and generation
        let (abs_index, generation) = decode_cbgr_ref(ref_val);
        // CBGR generation validation (Tier 0 only; skipped for Tier 1/2 sentinel)
        validate_cbgr_generation(state, abs_index, generation)?;
        let value = state.registers.get_absolute(abs_index);
        state.set_reg(dst, value);
        let destination = state.reg_base() + u32::from(dst.0);
        autodiff_record::propagate_arg_from_slot(state, Some(abs_index), destination);
    } else if let Some(slot) = int_tagged_bridge_slot(state, ref_val, "ptr_read")? {
        // **T0108 — Int-tagged BRIDGE address.**  `cbgr_allocate` returns
        // its user pointer Int-tagged (`Value::from_i64`), so a
        // `ptr_read(p)` over bridge memory arrives here, not in the
        // pointer-tagged arm above.  Without this the address fell through
        // to the identity fallback and `ptr_read` handed back the POINTER
        // instead of the pointee — an identity stub that reported success.
        //
        // Packed storage, so the read is the flat 8-byte scalar the write
        // side laid down (and the same bytes the AOT `Deref` loads), never
        // a NaN box.
        //
        // SAFETY: `bridge_scalar_slot` proved the full 8 bytes lie inside a
        // live bridge payload (the extent leaves the index on free).
        let raw = unsafe { std::ptr::read_unaligned(slot) };
        state.set_reg(dst, Value::from_i64(raw as i64));
    } else {
        // Fallback: return the value as-is (e.g., for unit types, nil, or plain integers)
        state.set_reg(dst, ref_val);
    }

    Ok(DispatchResult::Continue)
}

/// DerefMut (0x73) - Write through mutable reference (Tier 0).
///
/// Writes the value to the absolute register index stored in the reference.
/// This enables mutation through &mut parameters. Validates CBGR generation
/// before writing to detect use-after-free.
/// Store `value` FLAT into a live bridge allocation at `addr`.
///
/// ONE authority for both arms of `handle_deref_mut` — the Int-tagged
/// bridge address `cbgr_allocate` hands back, and the Ptr-tagged one the
/// same address becomes after `ptr as &unsafe T`. Bridge storage is
/// byte-addressable memory shared verbatim with `memcpy` / `load_byte`
/// and with AOT code, so a scalar occupies its own bytes and a record
/// occupies its field slots — never a NaN box, which is a tag into
/// interpreter-private storage.
///
/// Rebuild an object from a FLAT payload at `addr` — the twin of
/// [`bridge_flat_store`] (T1160).
///
/// The store side has understood records since it was written: its
/// non-scalar arm `copy_nonoverlapping`s the payload out of the object
/// and into byte-addressable memory. Nothing read it back. `ptr_read`
/// carries a one-byte width and returns `Value::from_i64`, so a record
/// round-tripped through raw memory came back as the FIRST 8 BYTES of
/// its payload, tagged as an Int:
///
/// ```text
/// type R is { a: Int, b: Int };   R { a: 41, b: 7 }
/// ptr_write(tp, r); ptr_read(tp)  ->  0x7ff9…0029 = Int(41)
/// ```
///
/// and the next `GetF` on that Int faulted. The store's own error text
/// already named the gap — "not recoverable by the matching read".
///
/// `size` is the payload's byte length (the caller's `T.size`, a
/// multiple of the 8-byte slot); `type_id` is the record type to
/// rebuild. Bounded by the extent's remaining room exactly like the
/// store, so a short extent reports instead of reading past its end.
pub(super) fn bridge_flat_load(
    state: &mut InterpreterState,
    addr: *const u8,
    room: usize,
    size: usize,
    type_id: crate::types::TypeId,
    op: &'static str,
) -> InterpreterResult<Value> {
    if size == 0 || size % std::mem::size_of::<Value>() != 0 {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "{op}: flat load of {size} byte(s) is not a whole number of \
                 {}-byte value slots",
                std::mem::size_of::<Value>()
            ),
        });
    }
    if room < size {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "{op}: {size}-byte flat load from an allocation with only \
                 {room} byte(s) left reads past its end"
            ),
        });
    }
    let obj = state.heap.alloc_record_fields(type_id, size)?;
    // SAFETY: `alloc` returned an object whose data section is `size`
    // bytes; the room check above proves `size` readable bytes at `addr`.
    unsafe {
        let dst = (obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE);
        std::ptr::copy_nonoverlapping(addr, dst, size);
    }
    state.record_allocation();
    Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
}

/// The copy is bounded on BOTH ends: by the object header's own
/// data-section `size` and by the room left in the extent.
pub(super) fn bridge_flat_store(
    state: &mut InterpreterState,
    addr: *mut u8,
    room: usize,
    value: Value,
    op: &'static str,
) -> InterpreterResult<DispatchResult> {
    if let Some(bits) = packed_scalar_bits(value) {
        if room < BRIDGE_SLOT_BYTES {
            return Err(InterpreterError::InvalidOperand {
                message: format!(
                    "{op}: {BRIDGE_SLOT_BYTES}-byte store into a bridge allocation                      with only {room} byte(s) left writes past its end",
                ),
            });
        }
        // SAFETY: the extent proved 8 readable/writable bytes at `addr`.
        unsafe {
            std::ptr::write_unaligned(addr as *mut u64, bits);
        }
    } else if value.is_ptr()
        && !value.is_nil()
        && state
            .heap
            .contains(value.as_ptr::<u8>() as *const heap::ObjectHeader)
    {
        // OWNERSHIP BEFORE INSPECTION.  `try_from_ptr` validates the SHAPE of
        // an address (marker bit clear, 8-aligned) and then DEREFERENCES it to
        // answer — so for a well-formed address that names nothing it does not
        // return `None`, it reads unmapped memory.  `Heap::contains` is the
        // ownership authority, and its own doc states the rule this arm was
        // breaking: "code that needs to inspect headers safely … must consult
        // this method first".  The sibling inspection site (`handle_clone`,
        // memory_collections.rs) already does.
        //
        // Without it the `non_scalar_bridge_store_reports_instead_of_corrupting`
        // regression SIGSEGV'd reading `header.size` at 0x100c — the guard that
        // exists to REPORT this exact input could not survive evaluating it, so
        // a reportable store crashed the interpreter instead.  A pointer the
        // heap does not own (a system buffer from `MemExtended::Alloc`, which
        // carries no header at all, or a corrupted register) now falls to the
        // reporting arm below rather than being read through.
        let obj = value.as_ptr::<u8>();
        let Some(header) = (unsafe { heap::ObjectHeader::try_from_ptr(obj) }) else {
            return Err(InterpreterError::InvalidOperand {
                message: format!(
                    "{op}: cannot store a non-scalar value ({:?}) into a packed                      bridge allocation — its NaN box is a tag into                      interpreter-private storage and is not recoverable by the                      matching read",
                    value.tag()
                ),
            });
        };
        let bytes = (header.size as usize).min(room);
        if bytes > 0 {
            // SAFETY: `room` bounds the destination inside a live bridge
            // payload and `header.size` bounds the source inside the
            // object's data section; the regions are distinct allocations.
            unsafe {
                std::ptr::copy_nonoverlapping(obj.add(heap::OBJECT_HEADER_SIZE), addr, bytes);
            }
        }
    } else {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "{op}: cannot store a non-scalar value ({:?}) into a packed bridge                  allocation",
                value.tag()
            ),
        });
    }
    state.heap.advance_epoch();
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_deref_mut(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let ref_reg = read_reg(state)?;
    let value_reg = read_reg(state)?;
    let ref_val = state.get_reg(ref_reg);
    let value = state.get_reg(value_reg);
    let origin = autodiff_record::register_origin(state, value_reg);
    store_referent(state, ref_val, value, origin)
}

pub(super) fn store_referent(
    state: &mut InterpreterState,
    ref_val: Value,
    value: Value,
    origin: Option<(TensorId, u64)>,
) -> InterpreterResult<DispatchResult> {
    super::cbgr_helpers::require_reference_write(state, ref_val)?;
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TracePtrwrite) {
        let addr = if ref_val.is_ptr() {
            ref_val.as_ptr::<u8>() as usize
        } else if ref_val.is_int() {
            ref_val.as_i64() as usize
        } else {
            0
        };
        eprintln!(
            "[ptrwrite] tag={:?} thin={} fat={} cbgrref={} ptr={} int={} addr={:#x} room={:?} \
             val_tag={:?}",
            ref_val.tag(),
            ref_val.is_thin_ref(),
            ref_val.is_fat_ref(),
            is_cbgr_ref(&ref_val),
            ref_val.is_ptr(),
            ref_val.is_int(),
            addr,
            bridge_extent_room(state, addr),
            value.tag()
        );
    }

    if state.config.count_instructions {
        state.stats.cbgr_stats.tier0_derefs += 1;
    }

    if ref_val.is_projected_slot() {
        state.heap.write_projected_element(ref_val, value)?;
        return Ok(DispatchResult::Continue);
    }

    // Handle ThinRef values (CBGR references stored in global table)
    if ref_val.is_thin_ref() {
        let thin_ref = state.heap.thin_ref(ref_val)?;
        if !thin_ref.is_null() {
            // Write Value to the memory location
            unsafe {
                std::ptr::write(thin_ref.ptr as *mut Value, value);
            }
            // Advance CBGR epoch on mutation
            state.heap.advance_epoch();
        }
        return Ok(DispatchResult::Continue);
    }

    // Handle FatRef values (CBGR references with metadata, T0829)
    if ref_val.is_fat_ref() {
        let fat_ref = ref_val.try_as_fat_ref().ok_or_else(|| {
            InterpreterError::InvalidOperand {
                message: "store_referent: invalid or stale FatRef slot".into(),
            }
        })?;
        state.heap.writable_slice_access(fat_ref)?;
        match fat_ref.reserved {
            1 => {
                // Packed [Byte; N] slice: write exactly 1 byte, never an 8-byte Value.
                let byte = value.try_as_i64().ok_or_else(|| {
                    InterpreterError::InvalidOperand {
                        message: "store_referent: expected integer byte for packed byte slice".into(),
                    }
                })? as u8;
                // SAFETY: writable_slice_access proved >= 1 writable byte at fat_ref.ptr().
                unsafe {
                    std::ptr::write(fat_ref.ptr(), byte);
                }
            }
            2 => {
                let word = value.try_as_i64().ok_or_else(|| {
                    InterpreterError::InvalidOperand {
                        message: "store_referent: expected integer for 2-byte packed slice".into(),
                    }
                })? as u16;
                // SAFETY: writable_slice_access proved >= 1 writable u16 slot at fat_ref.ptr().
                unsafe {
                    std::ptr::write_unaligned(fat_ref.ptr() as *mut u16, word);
                }
            }
            4 => {
                let word = value.try_as_i64().ok_or_else(|| {
                    InterpreterError::InvalidOperand {
                        message: "store_referent: expected integer for 4-byte packed slice".into(),
                    }
                })? as u32;
                // SAFETY: writable_slice_access proved >= 1 writable u32 slot at fat_ref.ptr().
                unsafe {
                    std::ptr::write_unaligned(fat_ref.ptr() as *mut u32, word);
                }
            }
            8 => {
                let word = value.try_as_u64_bits().ok_or_else(|| {
                    InterpreterError::InvalidOperand {
                        message: "store_referent: expected integer for 8-byte packed slice".into(),
                    }
                })?;
                // SAFETY: writable_slice_access proved >= 1 writable u64 slot at fat_ref.ptr().
                unsafe {
                    std::ptr::write_unaligned(fat_ref.ptr() as *mut u64, word);
                }
            }
            0x84 => {
                let f = value.try_as_f64().ok_or_else(|| {
                    InterpreterError::InvalidOperand {
                        message: "store_referent: expected float for f32 packed slice".into(),
                    }
                })? as f32;
                // SAFETY: writable_slice_access proved >= 1 writable f32 slot at fat_ref.ptr().
                unsafe {
                    std::ptr::write_unaligned(fat_ref.ptr() as *mut f32, f);
                }
            }
            0x88 => {
                let f = value.try_as_f64().ok_or_else(|| {
                    InterpreterError::InvalidOperand {
                        message: "store_referent: expected float for f64 packed slice".into(),
                    }
                })?;
                // SAFETY: writable_slice_access proved >= 1 writable f64 slot at fat_ref.ptr().
                unsafe {
                    std::ptr::write_unaligned(fat_ref.ptr() as *mut f64, f);
                }
            }
            _ => {
                // SAFETY: writable_slice_access proved >= 1 writable Value slot at fat_ref.ptr().
                unsafe {
                    std::ptr::write(fat_ref.ptr() as *mut Value, value);
                }
            }
        }
        // Advance CBGR epoch on mutation
        state.heap.advance_epoch();
        return Ok(DispatchResult::Continue);
    }

    if let Some(abs_index) = super::cbgr_helpers::live_register_slot(state, ref_val)? {
        state.registers.set_absolute(abs_index, value);
        autodiff_record::store_register_origin(state, abs_index, origin);
        // The validated slot and its scalar cell belong to the register
        // file. Replacing its word cannot write a managed descriptor or
        // its backing. The guest-visible mutation still ticks the clock.
        state.heap.advance_mutation_clock(true);
    } else if ref_val.is_ptr() && !ref_val.is_nil() {
        // Heap pointer deref-mut: write value at pointer location.
        let base_ptr = ref_val.as_ptr::<u8>();
        // **T0705 — the TAG does not name the LAYOUT.**
        // A bridge address may arrive Int-tagged (as `cbgr_allocate`
        // returns it) or Ptr-tagged (after `ptr as &unsafe T`, which is
        // how every stdlib builder spells it). The destination's
        // PROVENANCE decides how it must be written, not the tag on the
        // register — so the same flat store the Int-tagged arm performs
        // has to happen here too, or the identical program writes a
        // boxed Value or raw bytes depending on a cast.
        if let Some(room) = bridge_extent_room(state, base_ptr as usize) {
            return bridge_flat_store(state, base_ptr, room, value, "ptr_write");
        }
        // **T0374 — DerefMut twin of the Deref SHARED arm.**  `*shared = X`
        // must write THROUGH the carrier to the inner value cell (slot1); a
        // naive write at `base_ptr` lands on the Shared ObjectHeader and is
        // lost.  `shared_inner_cell` redirects only genuine Shared carriers —
        // non-Shared pointers (incl. `Heap<T>` CBGR cells, whose data pointer
        // already IS the inner cell) keep the identity write.  ONE whole-value
        // Shared authority shared with the Deref read side above.
        let write_ptr =
            shared_inner_cell(state, base_ptr).unwrap_or(base_ptr as *mut Value);
        // SAFETY: `write_ptr` is either `base_ptr` (a live heap Value slot) or
        // the guarded inner cell of a Shared carrier.
        unsafe {
            std::ptr::write(write_ptr, value);
        }
        // CBGR epoch advancement on heap mutation
        state.heap.advance_epoch();
        // Update the epoch in the AllocationHeader for this allocation.
        // Keyed off the ORIGINAL carrier pointer — a Shared carrier is not a
        // CBGR allocation, so this stays a no-op for the redirected case.
        // Header sits immediately before the data payload — see
        // `verum_common::layout::ALLOCATION_HEADER_SIZE` and
        // `ALLOCATION_HEADER_EPOCH_OFFSET`.
        let header_addr = (base_ptr as usize)
            .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
        if state.cbgr_allocations.contains(&header_addr) {
            unsafe {
                let epoch_ptr = (header_addr
                    + verum_common::layout::ALLOCATION_HEADER_EPOCH_OFFSET as usize)
                    as *mut u16;
                *epoch_ptr = state.heap.current_epoch();
            }
        }
    } else if let Some(slot) = int_tagged_bridge_slot(state, ref_val, "ptr_write")? {
        // **T0108 — Int-tagged BRIDGE address (the silent-no-op leg).**
        // `cbgr_allocate` returns its user pointer Int-tagged, so every
        // `ptr_write` over bridge memory landed here — where, before this
        // arm existed, the `if/else if` chain simply ENDED.  The handler
        // returned `Continue` having written nothing: the store vanished
        // and the program reported success.
        //
        // Packed storage: the scalar goes in FLAT, so `load_byte` /
        // `memcpy` observe the value's own bytes and the AOT store of the
        // same program produces the same memory.
        // The Int-tagged bridge address `cbgr_allocate` returns —
        // same store, ONE authority (see `bridge_flat_store`).
        if let Some(room) = bridge_extent_room(state, ref_val.as_i64() as usize) {
            return bridge_flat_store(state, slot as *mut u8, room, value, "ptr_write");
        }
        let Some(bits) = packed_scalar_bits(value) else {
            return Err(InterpreterError::InvalidOperand {
                message: format!(
                    "ptr_write: cannot store a non-scalar value ({:?}) into a packed \
                     bridge allocation — its NaN box is a tag into interpreter-private \
                     storage and is not recoverable by the matching ptr_read",
                    value.tag()
                ),
            });
        };
        // SAFETY: `bridge_scalar_slot` proved the full 8 bytes lie inside a
        // live bridge payload (the extent leaves the index on free).
        unsafe {
            std::ptr::write_unaligned(slot, bits);
        }
        // Epoch advancement + header epoch stamp, exactly as the
        // pointer-tagged arm above does for the same allocations — the
        // tag a bridge address happens to carry must not change whether a
        // mutation is temporally observable.
        state.heap.advance_epoch();
        let header_addr = (ref_val.as_i64() as usize)
            .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
        if state.cbgr_allocations.contains(&header_addr) {
            // SAFETY: membership proves a live 32-byte AllocationHeader at
            // `header_addr`; the offset is the canonical layout constant.
            unsafe {
                let epoch_ptr = (header_addr
                    + verum_common::layout::ALLOCATION_HEADER_EPOCH_OFFSET as usize)
                    as *mut u16;
                *epoch_ptr = state.heap.current_epoch();
            }
        }
    }
    Ok(DispatchResult::Continue)
}

/// ChkRef (0x74) - Check reference validity (Tier 0 CBGR validation).
///
/// Validates the CBGR generation and epoch of a reference.
/// Supports both register-based and heap-based CBGR references.
///
/// If the generation has been bumped (variable went out of scope) or
/// the epoch has advanced (generation wrapped around), this panics
/// with a use-after-free error.
pub(in super::super) fn handle_chk_ref(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let ref_reg = read_reg(state)?;
    let ref_val = state.get_reg(ref_reg);
    super::memory_collections::Locals::observe_detach_address(state, ref_val);
    validate_reference(state, ref_val)?;
    if state.config.count_instructions {
        state.stats.cbgr_stats.cbgr_checks += 1;
    }
    Ok(DispatchResult::Continue)
}

pub(super) fn validate_reference(state: &InterpreterState, ref_val: Value) -> InterpreterResult<()> {
    if ref_val.is_projected_slot() {
        state.heap.projection_capabilities(ref_val)?;
        return Ok(());
    }
    if is_cbgr_ref(&ref_val) {
        // Register-based CBGR reference
        let (abs_index, generation) = decode_cbgr_ref(ref_val);
        validate_cbgr_generation(state, abs_index, generation)?;
    } else if ref_val.is_ptr() && !ref_val.is_nil() {
        // Heap-based CBGR reference - validate AllocationHeader.
        // Field offsets sourced from `verum_common::layout`.
        let ptr_addr = ref_val.as_ptr::<u8>() as usize;
        let header_addr =
            ptr_addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);

        if state.cbgr_allocations.contains(&header_addr) {
            // Read generation and flags from AllocationHeader.
            let generation = unsafe {
                *((header_addr + verum_common::layout::ALLOCATION_HEADER_GENERATION_OFFSET as usize)
                    as *const u32)
            };
            let flags = unsafe {
                *((header_addr + verum_common::layout::ALLOCATION_HEADER_FLAGS_OFFSET as usize)
                    as *const u32)
            };

            // Check if allocation has been freed
            if flags & (verum_common::cbgr::flags::FREED | verum_common::cbgr::flags::REVOKED) != 0 {
                return Err(InterpreterError::CbgrPanic {
                    failure: CbgrFailure { kind: CbgrViolationKind::UseAfterFree,
                        target: CbgrTarget::Address(ptr_addr), expected: None, actual: None },
                    message: "CBGR use-after-free: allocation has been freed".to_string(),
                });
            }

            // Check epoch against reference creation epoch
            if let Some(&ref_epoch) = state.cbgr_ref_creation_epoch.get(&ptr_addr) {
                let current_epoch = state.heap.epoch();
                // Allow some drift but detect major epoch skips
                if current_epoch.wrapping_sub(ref_epoch) > 0x1000_0000 {
                    return Err(InterpreterError::CbgrPanic {
                        failure: CbgrFailure { kind: CbgrViolationKind::EpochExpired,
                            target: CbgrTarget::Address(ptr_addr), expected: Some(ref_epoch), actual: Some(current_epoch) },
                        message: format!(
                            "CBGR epoch mismatch: reference epoch {}, current {}",
                            ref_epoch, current_epoch
                        ),
                    });
                }
            }

            // Validate generation hasn't changed unexpectedly
            // (This would indicate the object was deallocated and reallocated)
            if generation == 0 {
                return Err(InterpreterError::CbgrPanic {
                    failure: CbgrFailure { kind: CbgrViolationKind::InvalidReference,
                        target: CbgrTarget::Address(ptr_addr), expected: None, actual: Some(0) },
                    message: "CBGR validation failed: invalid generation (0)".to_string(),
                });
            }
        }
    }

    Ok(())
}

/// Boolean observation of the same generation, epoch and liveness checks as ChkRef.
pub(in super::super) fn validate_ref_bool(state: &InterpreterState, value: Value) -> bool {
    !value.is_nil() && validate_reference(state, value).is_ok()
}

/// The proof tier controls lifetime validation. Only a mutable borrow grants writes.
pub(in super::super) fn handle_ref_checked<const MUTABLE: bool>(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let outcome = unchecked_generation_borrow::<MUTABLE>(state)?;
    let refs = &mut state.stats.cbgr_stats.tier1_refs;
    *refs = refs.wrapping_add(1);
    Ok(outcome)
}

pub(in super::super) fn handle_ref_unsafe<const MUTABLE: bool>(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let outcome = unchecked_generation_borrow::<MUTABLE>(state)?;
    let refs = &mut state.stats.cbgr_stats.tier2_refs;
    *refs = refs.wrapping_add(1);
    Ok(outcome)
}

fn unchecked_generation_borrow<const MUTABLE: bool>(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let index = state.registers.physical_slot(state.reg_base() + u32::from(src.0));
    let reference = if MUTABLE {
        encode_cbgr_ref_mut(index, CBGR_NO_CHECK_GENERATION)
    } else {
        encode_cbgr_ref(index, CBGR_NO_CHECK_GENERATION)
    };
    state.set_reg(dst, reference);
    Ok(DispatchResult::Continue)
}

/// Destroy an owned value using exact source declarations and current witnesses.
pub(in super::super) fn handle_drop_typed(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    use super::typed_sites::{Action, Site};
    let site = Site::current(state);
    if let Some((next, src, action)) = site.and_then(|s| s.lookup(state)) {
        match action {
            Action::Retire { reference } if reference || state.config.typed_copy_limits.max_work != 0 => {
                state.set_pc(next);
                retire_typed_slot(state, src);
                return Ok(DispatchResult::Continue);
            }
            Action::RetireArray { length } if state.config.typed_copy_limits.max_work != 0 => {
                state.set_pc(next);
                let value = state.get_reg(src);
                retire_typed_slot(state, src);
                if value.is_regular_ptr() {
                    state
                        .transient
                        .local_lists
                        .dropped(state.call_stack.depth(), src, value, length);
                }
                return Ok(DispatchResult::Continue);
            }
            Action::Text => {
                state.set_pc(next);
                return drop_typed_text(state, src);
            }
            Action::Destroy(prepared) => {
                state.set_pc(next);
                return apply_typed_drop(state, src, &prepared);
            }
            Action::GenericDrop(template) => {
                state.set_pc(next);
                return handle_drop_typed_generic(state, src, &template);
            }
            _ => {}
        }
    }
    let src = read_reg(state)?;
    let ty = read_type_ref(state)?;
    // References cost no ownership work. An immediate owner's Ignore plan
    // consumed one unit in each independent walk. Keep the zero-budget
    // rejection on the checked path, before the slot is retired.
    if crate::drop_plan::has_trivial_cleanup(&ty)
        && (state.config.typed_copy_limits.max_work != 0
            || matches!(ty, crate::types::TypeRef::Reference { .. }))
    {
        if let Some(site) = site {
            site.link(state, src, Action::Retire {
                reference: matches!(ty, crate::types::TypeRef::Reference { .. }),
            });
        }
        retire_typed_slot(state, src);
        return Ok(DispatchResult::Continue);
    }
    if matches!(ty, crate::types::TypeRef::Concrete(TypeId::TEXT)) {
        if let Some(site) = site {
            site.link(state, src, Action::Text);
        }
        return drop_typed_text(state, src);
    }
    use super::flat_drop::{Plans, Prepared};
    // The shared handle survives reentrant drops even if a callback evicts
    // this declaration. Every visit still validates and consumes its own value.
    let cached = |ty: &crate::types::TypeRef| state.drop_plans.as_deref()?.find(&state.module, ty);
    let closed = super::flat_drop::simple(&ty);
    if closed && let Some(prepared) = cached(&ty) {
        if let Some(site) = site {
            site.link(state, src, Action::Destroy(prepared.clone()));
        }
        return apply_typed_drop(state, src, &prepared);
    }
    if !closed {
        if let Some(site) = site
            && super::flat_drop::simple_generic_template(&ty)
        {
            let shared_ty = verum_common::Shared::new(ty);
            site.link(state, src, Action::GenericDrop(shared_ty.clone()));
            return handle_drop_typed_generic(state, src, &shared_ty);
        }
        return handle_drop_typed_generic(state, src, &ty);
    }
    let ty = state.resolve_generic_witness(&ty)?;
    let plan = crate::drop_plan::build(&state.module, &ty).map_err(|message| {
        InterpreterError::InvalidOperand {
            message: format!(
                "{message} for {} in {}",
                state.module.display_type_ref(&ty),
                state.call_stack.frame_names(&state.module, 8),
            ),
        }
    })?;
    if matches!(plan, crate::drop_plan::DropPlan::Ignore) {
        if let Some(site) = site {
            let action = match &ty {
                crate::types::TypeRef::Array { length, .. } => {
                    Action::RetireArray { length: *length }
                }
                _ => Action::Retire { reference: false },
            };
            site.link(state, src, action);
        }
        let prepared = Prepared {
            ty,
            plan,
            flat: None,
        };
        return apply_typed_drop(state, src, &prepared);
    }
    if matches!(plan, crate::drop_plan::DropPlan::Text) {
        if let Some(site) = site {
            site.link(state, src, Action::Text);
        }
        return drop_typed_text(state, src);
    }
    let flat = super::flat_drop::flat_work(&state.module, &ty, &plan);
    let prepared = Prepared { ty, plan, flat };
    if prepared.reusable() {
        let shared = Plans::remember(&mut state.drop_plans, &state.module, prepared);
        if let Some(site) = site {
            site.link(state, src, Action::Destroy(shared.clone()));
        }
        return apply_typed_drop(state, src, &shared);
    }
    apply_typed_drop(state, src, &prepared)
}

/// Resolve a generic `TypeRef` operand in the current frame without allocating
/// temporary `TypeRef` vectors on hot concrete-instantiated paths (`T`, `Maybe<T>`,
/// `List<T>`, `Map<K, V>`), falling back to full witness substitution otherwise.
fn handle_drop_typed_generic(
    state: &mut InterpreterState,
    src: Reg,
    ty: &crate::types::TypeRef,
) -> InterpreterResult<DispatchResult> {
    use super::flat_drop::{Plans, Prepared};
    use crate::types::TypeRef;

    let frame_arg = |param_id: crate::types::TypeParamId| -> Option<&TypeRef> {
        let args = state.call_stack.current_generic_witnesses()?;
        if args.len() as u64 > u64::from(u16::MAX) + 1 {
            return None;
        }
        let function = state
            .call_stack
            .current()
            .and_then(|frame| state.get_function(frame.function))?;
        if args.len() > function.type_params.len() {
            args.get(usize::from(param_id.0))
        } else {
            function
                .type_params
                .iter()
                .zip(args)
                .rev()
                .find_map(|(p, arg)| (p.id == param_id).then_some(arg))
        }
    };

    // Fast zero-allocation resolution for `Generic(param)` -> `Concrete(cid)`.
    if let TypeRef::Generic(param_id) = ty
        && let Some(TypeRef::Concrete(cid)) = frame_arg(*param_id)
    {
        if *cid == TypeId::TEXT {
            return drop_typed_text(state, src);
        }
        if state.config.typed_copy_limits.max_work != 0
            && matches!(
                *cid,
                TypeId::UNIT
                    | TypeId::BOOL
                    | TypeId::INT
                    | TypeId::FLOAT
                    | TypeId::CHAR
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::F32
            )
        {
            retire_typed_slot(state, src);
            return Ok(DispatchResult::Continue);
        }
        let concrete = TypeRef::Concrete(*cid);
        if state.config.typed_copy_limits.max_work != 0
            && crate::drop_plan::has_trivial_cleanup(&concrete)
        {
            retire_typed_slot(state, src);
            return Ok(DispatchResult::Continue);
        }
        if let Some(prepared) = state
            .drop_plans
            .as_deref()
            .and_then(|p| p.find(&state.module, &concrete))
        {
            return apply_typed_drop(state, src, &prepared);
        }
    }

    // Fast zero-allocation resolution for `Instantiated { base, args }` whose
    // arguments are all `Concrete` or `Generic` resolving to `Concrete`.
    if let TypeRef::Instantiated { base, args } = ty
        && *base != TypeId::ARRAY
        && !args.is_empty()
        && args.len() <= 4
    {
        let mut concrete_ids = [TypeId::UNIT; 4];
        let mut all_concrete = true;
        for (slot, arg) in concrete_ids.iter_mut().zip(args.iter()) {
            match arg {
                TypeRef::Concrete(cid) => *slot = *cid,
                TypeRef::Generic(pid) => {
                    if let Some(TypeRef::Concrete(cid)) = frame_arg(*pid) {
                        *slot = *cid;
                    } else {
                        all_concrete = false;
                        break;
                    }
                }
                _ => {
                    all_concrete = false;
                    break;
                }
            }
        }
        if all_concrete
            && let Some(prepared) = state
                .drop_plans
                .as_deref()
                .and_then(|p| p.find_instantiated_concrete(&state.module, *base, &concrete_ids[..args.len()]))
        {
            return apply_typed_drop(state, src, &prepared);
        }
    }

    let resolved = state.resolve_generic_witness(ty)?;
    // Only a lexical reference bypasses the root charge. A generic
    // witness still owes the visit even when it resolves to a reference.
    if state.config.typed_copy_limits.max_work != 0
        && crate::drop_plan::has_trivial_cleanup(&resolved)
    {
        retire_typed_slot(state, src);
        return Ok(DispatchResult::Continue);
    }
    if matches!(resolved, TypeRef::Concrete(TypeId::TEXT)) {
        return drop_typed_text(state, src);
    }
    if let Some(prepared) = state
        .drop_plans
        .as_deref()
        .and_then(|p| p.find(&state.module, &resolved))
    {
        return apply_typed_drop(state, src, &prepared);
    }
    let plan = crate::drop_plan::build(&state.module, &resolved).map_err(|message| {
        InterpreterError::InvalidOperand {
            message: format!(
                "{message} for {} in {}",
                state.module.display_type_ref(&resolved),
                state.call_stack.frame_names(&state.module, 8),
            ),
        }
    })?;
    if matches!(plan, crate::drop_plan::DropPlan::Text) {
        return drop_typed_text(state, src);
    }
    let flat = super::flat_drop::flat_work(&state.module, &resolved, &plan);
    let prepared = Prepared {
        ty: resolved,
        plan,
        flat,
    };
    if prepared.reusable() {
        let shared = Plans::remember(&mut state.drop_plans, &state.module, prepared);
        return apply_typed_drop(state, src, &shared);
    }
    apply_typed_drop(state, src, &prepared)
}

/// Checked leaf destruction for `DropPlan::Text` without building general
/// graph-traversal workspaces. Enforces the exact work budget, producer
/// storage receipt, slot retirement, exception preservation, and local-borrow
/// cleanup invariants of `apply_typed_drop`.
#[inline]
pub(crate) fn drop_typed_text(
    state: &mut InterpreterState,
    src: Reg,
) -> InterpreterResult<DispatchResult> {
    if state.config.typed_copy_limits.max_work == 0 {
        return Err(InterpreterError::InvalidOperand {
            message: "typed destruction exceeds its runtime work budget".into(),
        });
    }
    let value = state.get_reg(src);
    if value.is_unit() {
        retire_typed_slot(state, src);
        return Ok(DispatchResult::Continue);
    }
    if value.is_small_string() {
        retire_typed_slot(state, src);
        if state.current_exception.is_some() {
            let original = state.current_exception.take();
            super::exceptions::discard_unread_panic(state)?;
            state.current_exception = original;
        }
        super::memory_collections::Locals::after_cleanup(state);
        return Ok(DispatchResult::Continue);
    }
    let storage = super::text_storage::TextStorage::checked(state, value)?;
    storage.validate_release(state)?;
    retire_typed_slot(state, src);
    storage.destroy_validated(state);
    if state.current_exception.is_some() {
        let original = state.current_exception.take();
        super::exceptions::discard_unread_panic(state)?;
        state.current_exception = original;
    }
    super::memory_collections::Locals::after_cleanup(state);
    Ok(DispatchResult::Continue)
}

/// Callback-free destruction for `DropTyped { src, type_ref: List<Text> }`
/// invoked from `JitRuntimeBridge` (T6999).
///
/// Uses the cached `Prepared` plan for `Instantiated { base: list_type_id, args: [TEXT] }`
/// and executes ONLY callback-free paths:
/// - `Unit` slot -> retires slot immediately.
/// - `DropPlan::Glue { canonical_list_cleanup: Some(Text) }` -> delegates to
///   single-pass atomic `list_storage::try_fast_drop_canonical_list_root`.
/// - `DropPlan::SequenceStorage { fixed_length: None, element: Text }` ->
///   delegates to callback-free `apply_typed_drop`.
///
/// Returns `Ok(None)` with ZERO mutations when a list requires Tier-0 `Drop`
/// glue (custom destructor, non-private backing, metered/traced guard, or
/// aliased non-literal elements) so the JIT cleanly deopts at `vbc_pc`.
pub(crate) fn try_drop_typed_canonical_list_text(
    state: &mut InterpreterState,
    src: Reg,
    list_type_id: TypeId,
) -> InterpreterResult<Option<DispatchResult>> {
    use super::flat_drop::{Plans, Prepared};
    use crate::drop_plan::{CanonicalListCleanup, DropPlan};
    use crate::types::TypeRef;

    if state.config.typed_copy_limits.max_work == 0 {
        return Err(InterpreterError::InvalidOperand {
            message: "typed destruction exceeds its runtime work budget".into(),
        });
    }
    let value = state.get_reg(src);
    if value.is_unit() {
        retire_typed_slot(state, src);
        return Ok(Some(DispatchResult::Continue));
    }
    let prepared = if let Some(cached) = state.drop_plans.as_deref().and_then(|p| {
        p.find_instantiated_concrete(&state.module, list_type_id, &[TypeId::TEXT])
    }) {
        cached
    } else {
        let ty = TypeRef::Instantiated {
            base: list_type_id,
            args: vec![TypeRef::Concrete(TypeId::TEXT)],
        };
        let plan = crate::drop_plan::build(&state.module, &ty).map_err(|message| {
            InterpreterError::InvalidOperand {
                message: format!(
                    "{message} for {} in {}",
                    state.module.display_type_ref(&ty),
                    state.call_stack.frame_names(&state.module, 8),
                ),
            }
        })?;
        let flat = super::flat_drop::flat_work(&state.module, &ty, &plan);
        let prepared = Prepared { ty, plan, flat };
        if prepared.reusable() {
            Plans::remember(&mut state.drop_plans, &state.module, prepared)
        } else {
            verum_common::Shared::new(prepared)
        }
    };
    match &prepared.plan {
        DropPlan::Glue {
            canonical_list_cleanup: Some(CanonicalListCleanup::Text),
            ..
        } => super::list_storage::try_fast_drop_canonical_list_root(
            state,
            src,
            value,
            &prepared.plan,
        ),
        DropPlan::SequenceStorage {
            fixed_length: None,
            element,
            ..
        } if matches!(element.as_ref(), DropPlan::Text) => {
            apply_typed_drop(state, src, &prepared).map(Some)
        }
        _ => Ok(None),
    }
}

fn apply_typed_drop(
    state: &mut InterpreterState,
    src: Reg,
    prepared: &super::flat_drop::Prepared,
) -> InterpreterResult<DispatchResult> {
    let super::flat_drop::Prepared { ty, plan, flat } = prepared;
    let budget = state.config.typed_copy_limits.max_work;
    let value = state.get_reg(src);
    // Both walks charge their own root, then immediately skip it in this
    // case. Keep witness/plan errors even on a vacant slot and preserve the
    // zero-budget refusal. No callback can replace a pending exception.
    if budget != 0 && empty_drop(value, plan) {
        retire_typed_slot(state, src);
        if let crate::types::TypeRef::Array { length, .. } = ty
            && value.is_regular_ptr()
        {
            state.transient.local_lists.dropped(state.call_stack.depth(), src, value, *length);
        }
        return Ok(DispatchResult::Continue);
    }
    if state.current_exception.is_none()
        && let Some(work) = *flat
        && work <= budget
    {
        let object = flat_owner_object(state, value, plan)?;
        return retire_flat_record(state, src, value, object);
    }
    if matches!(
        plan,
        crate::drop_plan::DropPlan::Glue {
            canonical_list_cleanup: Some(_),
            ..
        }
    ) && let Some(outcome) =
        super::list_storage::try_fast_drop_canonical_list_root(state, src, value, plan)?
    {
        return Ok(outcome);
    }
    validate_typed_drop(state, value, plan)?;
    let fast_canonical_list =
        super::list_storage::will_fast_drop_canonical_list(state, value, plan);
    if matches!(plan, crate::drop_plan::DropPlan::Glue { .. }) && !fast_canonical_list {
        super::memory_collections::Locals::before_glue(state, src, value, ty, plan);
        super::memory_collections::Locals::arm_detach(state, src, value, plan);
    }
    // Consume the owner before a destructor can reenter the interpreter.
    retire_typed_slot(state, src);
    // A destructor can catch a separate panic while this frame is retiring
    // the owners of an outer one. The outer packet stays in this call until
    // the original handler executes its rethrow.
    let pending = state.current_exception.take();
    let dropped = execute_drop_plan(state, value, plan, pending.is_some());
    let outcome = finish_drop_dispatch(state, pending, dropped)?;
    // Only a completed, callback-free drop may discharge an earlier grant.
    if (matches!(plan, crate::drop_plan::DropPlan::Text) || fast_canonical_list)
        && matches!(outcome, DispatchResult::Continue)
    {
        super::memory_collections::Locals::after_cleanup(state);
    }
    Ok(outcome)
}

/// Recheck the live owner and exact extent on every visit. Ignore children
/// have no cleanup and there is no callback between validation and release,
/// so no field or address needs to survive retirement.
fn flat_owner_object(state: &InterpreterState, value: Value, plan: &crate::drop_plan::DropPlan)
    -> InterpreterResult<heap::Object>
{
    let Some(_) = typed_drop_fields(state, value, plan)? else {
        return Err(InterpreterError::InvalidOperand { message: "missing record owner".into() });
    };
    let pointer = value.as_ptr::<heap::ObjectHeader>();
    // SAFETY: typed_drop_fields just verified live heap membership and header validity.
    unsafe { heap::Object::from_raw(pointer) }
        .ok_or_else(|| InterpreterError::InvalidOperand { message: "missing record owner".into() })
}

fn retire_flat_record(state: &mut InterpreterState, src: Reg, value: Value, object: heap::Object)
    -> InterpreterResult<DispatchResult>
{
    let fields = super::memory_collections::Locals::retiring_record(state, src, value);
    retire_typed_slot(state, src);
    // SAFETY: `flat_owner_object` just verified this live allocation and neither
    // `retiring_record` nor `retire_typed_slot` invokes guest code or frees `object`.
    unsafe { state.heap.free(object) };
    if let Some(fields) = fields {
        fields.release(state);
    }
    Ok(DispatchResult::Continue)
}

pub(super) fn retire_typed_slot(state: &mut InterpreterState, src: Reg) {
    let base = state.reg_base();
    retire_register(&mut state.registers, base, src);
}

#[inline]
pub(crate) fn retire_register(registers: &mut crate::interpreter::RegisterFile, base: u32, src: Reg) {
    registers.set(base, src, Value::unit());
    registers.bump_generation(registers.physical_slot(base + u32::from(src.0)));
}

#[inline]
fn empty_drop(value: Value, plan: &crate::drop_plan::DropPlan) -> bool {
    value.is_unit() || matches!(plan, crate::drop_plan::DropPlan::Ignore)
}

use crate::drop_plan::DropPlan as CleanupPlan;

/// Keep the declaration index selected while validating the tag. Tags need
/// not be contiguous and empty alternatives have no unique slice address.
fn drop_variant(variants: &[(u32, verum_common::List<CleanupPlan>)], tag: u32)
    -> InterpreterResult<usize>
{
    variants.iter().position(|(declared, _)| *declared == tag)
        .ok_or_else(|| InterpreterError::Panic { message: "typed destruction sum tag is not declared".into() })
}

struct DropFields {
    payload: *mut Value,
    variant: usize,
    count: usize,
}

fn typed_drop_fields(state: &InterpreterState, value: Value, plan: &CleanupPlan)
    -> InterpreterResult<Option<DropFields>>
{
    use crate::drop_plan::DropPlan;
    if empty_drop(value, plan) { return Ok(None); }
    if matches!(plan, DropPlan::Glue { .. })
        && super::list_storage::OwnedElements::resolve(state, value, plan)?.is_some()
    {
        // A verified List storage producer is also a receiver for its declared Drop.
        return Ok(None);
    }
    let (owner, record, variants) = match plan {
        DropPlan::Ignore => return Ok(None),
        DropPlan::TensorStorage => {
            state.heap.tensor_owner(value)?;
            return Ok(None);
        }
        DropPlan::Text => {
            if !value.is_small_string() {
                super::text_storage::TextStorage::checked(state, value)?.validate_release(state)?;
            }
            return Ok(None);
        }
        DropPlan::Callable { signature } => {
            state.heap.validate_callable(&state.module, value, signature)?;
            return Ok(None);
        }
        DropPlan::SequenceStorage { .. } => return Err(InterpreterError::Panic {
            message: "sequence destruction requires its live element storage".into(),
        }),
        DropPlan::Glue { owner, .. } => (*owner, None, None),
        DropPlan::Record { owner, fields, .. } => (*owner, Some(fields.as_slice()), None),
        DropPlan::Sum { owner, variants } => (*owner, None, Some(variants)),
    };
    if !value.is_regular_ptr() {
        return Err(InterpreterError::Panic { message: "typed destruction value is not an owned object".into() });
    }
    let pointer = value.as_ptr::<heap::ObjectHeader>();
    if !state.heap.contains(pointer) {
        return Err(InterpreterError::Panic { message: format!(
            "typed destruction value is not a live owned object for {} in {}",
            state.module.get_type_name(owner).unwrap_or_else(|| format!("{owner:?}")),
            state.call_stack.frame_names(&state.module, 8),
        ) });
    }
    // SAFETY: exact allocation membership precedes all header/payload reads.
    let header = unsafe { &*pointer };
    if !header.is_valid() || header.type_id != owner {
        return Err(InterpreterError::Panic { message: format!("typed destruction nominal owner mismatch: expected {owner:?}, found {:?}", header.type_id) });
    }
    if matches!(plan, DropPlan::Glue { .. }) {
        let declaration = state.module.get_type(owner).expect("DropPlan carries a declared owner");
        if !header.layout_matches_descriptor(declaration) {
            return Err(InterpreterError::Panic { message: "typed destruction Drop receiver extent does not match its declaration".into() });
        }
        return Ok(None);
    }
    let mut offset = heap::OBJECT_HEADER_SIZE;
    let (variant, count) = if let Some(variants) = variants {
        if header.size < 8 { return Err(InterpreterError::Panic { message: "typed destruction sum is truncated".into() }); }
        let tag = unsafe { heap::variant_tag(pointer.cast()) };
        offset += 8;
        let variant = drop_variant(variants.as_slice(), tag)?;
        (variant, variants[variant].1.len())
    } else if let Some(fields) = record { (0, fields.len()) } else { return Ok(None); };
    let slots = if matches!(plan, DropPlan::Record { .. }) && owner != TypeId::TUPLE {
        count.max(1)
    } else { count };
    if header.size as usize != offset - heap::OBJECT_HEADER_SIZE + slots * std::mem::size_of::<Value>() {
        return Err(InterpreterError::Panic { message: "typed destruction payload extent does not match its declaration".into() });
    }
    // SAFETY: the checked owner covers the declared payload, including the tag if present.
    let payload = unsafe { pointer.cast::<u8>().add(offset).cast() };
    Ok(Some(DropFields { payload, variant, count }))
}

mod owned_plan;

/// Borrow declarations from the caller when possible. Synthesized plans
/// for runtime containers and closure captures live as long as their work.
#[derive(Clone)]
enum WorkPlan<'a> {
    Borrowed(&'a CleanupPlan),
    Generated(owned_plan::OwnedPlan),
}

impl<'a> WorkPlan<'a> {
    fn generated(plan: CleanupPlan) -> Self {
        match plan {
            CleanupPlan::Ignore => Self::Borrowed(&CleanupPlan::Ignore),
            CleanupPlan::Text => Self::Borrowed(&CleanupPlan::Text),
            CleanupPlan::TensorStorage => Self::Borrowed(&CleanupPlan::TensorStorage),
            _ => Self::Generated(owned_plan::OwnedPlan::new(plan)),
        }
    }

    fn plan(&self) -> &CleanupPlan {
        match self {
            Self::Borrowed(plan) => plan,
            Self::Generated(cursor) => cursor.plan(),
        }
    }

    fn at(plan: &CleanupPlan, variant: usize, index: usize) -> &CleanupPlan {
        match plan {
            CleanupPlan::SequenceStorage { element, .. } => element,
            CleanupPlan::Record { fields, .. } => &fields[index],
            CleanupPlan::Sum { variants, .. } => &variants[variant].1[index],
            _ => unreachable!("only a checked composite has payload fields"),
        }
    }

    // A borrowed sequence element is the one in the current declaration.
    // A List resolved from concrete type arguments owns its newly built plan.
    fn element(&self, element: std::borrow::Cow<'_, CleanupPlan>) -> Self {
        match element {
            std::borrow::Cow::Borrowed(_) => self.child(0, 0),
            std::borrow::Cow::Owned(plan) => Self::generated(plan),
        }
    }

    fn child(&self, variant: usize, index: usize) -> Self {
        match self {
            Self::Borrowed(plan) => Self::Borrowed(Self::at(plan, variant, index)),
            Self::Generated(cursor) => Self::Generated(cursor.child(variant, index)),
        }
    }
}

type DropStack<'a> = smallvec::SmallVec<[DropWork<'a>; 2]>;

/// Runtime ownership graphs can be deeper than their finite declaration plans.
/// Both phases traverse them with a bounded work list on the ordinary stack.
enum DropWork<'a> {
    Value(Value, WorkPlan<'a>),
    // After detachment retain only owning words, never the list backing.
    TextBatch(smallvec::SmallVec<[Value; 2]>),
    Field { owner: Value, generation: u32, offset: usize, plan: WorkPlan<'a> },
    Free { owner: Value, generation: u32 },
    FreeMap(super::flat_map::PendingDrop),
}

fn live_drop_owner(state: &InterpreterState, owner: Value, generation: u32)
    -> InterpreterResult<*mut heap::ObjectHeader>
{
    let pointer = owner.as_ptr::<heap::ObjectHeader>();
    if !state.heap.contains(pointer) {
        return Err(InterpreterError::Panic {
            message: "typed destruction owner was retired during field cleanup".into(),
        });
    }
    // SAFETY: exact live allocation membership precedes header inspection.
    let header = unsafe { &*pointer };
    if !header.is_valid() || header.generation != generation {
        return Err(InterpreterError::Panic {
            message: "typed destruction owner changed during field cleanup".into(),
        });
    }
    Ok(pointer)
}

fn release_drop_owner(state: &mut InterpreterState, owner: Value, generation: u32)
    -> InterpreterResult<()>
{
    let pointer = live_drop_owner(state, owner, generation)?;
    // SAFETY: the same allocation still owns the storage after its cleanup.
    let object = unsafe { heap::Object::from_raw(pointer) }.expect("checked live owner");
    unsafe { state.heap.free(object); }
    Ok(())
}

fn remaining_drop_work(budget: usize, count: usize) -> InterpreterResult<usize> {
    budget.checked_sub(count).ok_or_else(|| InterpreterError::InvalidOperand {
        message: "typed destruction exceeds its runtime work budget".into(),
    })
}

fn reserve_drop_slots<T: smallvec::Array>(work: &mut smallvec::SmallVec<T>, count: usize)
    -> InterpreterResult<()>
{
    work.try_reserve(count).map_err(|_| InterpreterError::InvalidOperand {
        message: "cannot allocate typed destruction workspace".into(),
    })
}

fn reserve_drop_work(work: &mut DropStack<'_>, count: usize, budget: &mut usize)
    -> InterpreterResult<()>
{
    let remaining = remaining_drop_work(*budget, count)?;
    reserve_drop_slots(work, count)?;
    *budget = remaining;
    Ok(())
}

fn push_drop_work<'a>(work: &mut DropStack<'a>, item: DropWork<'a>, budget: &mut usize)
    -> InterpreterResult<()>
{
    reserve_drop_work(work, 1, budget)?;
    work.push(item);
    Ok(())
}

// A Map repeats the same two declarations in every occupied bucket.
// Compile the pair once per walk. Ignore consumes fuel but cannot invoke
// user code, observe a sibling or require a queue slot. No addresses,
// slot values or ownership permissions survive the walk.
enum BucketDrop<'a> {
    Empty,
    One { index: usize, action: WorkPlan<'a> },
    Both([WorkPlan<'a>; 2]),
}

// One local discriminant at most over the old two-plan workspace.
const _: () = assert!(
    size_of::<BucketDrop<'static>>() <= size_of::<[WorkPlan<'static>; 2]>() + size_of::<usize>()
);

impl<'a> BucketDrop<'a> {
    fn prepare(pair: [CleanupPlan; 2]) -> Self {
        use CleanupPlan::Ignore;
        match pair {
            [Ignore, Ignore] => Self::Empty,
            [key, Ignore] => Self::One { index: 0, action: WorkPlan::generated(key) },
            [Ignore, value] => Self::One { index: 1, action: WorkPlan::generated(value) },
            both => Self::Both(both.map(WorkPlan::generated)),
        }
    }

    #[inline]
    fn queue<const REVERSE: bool>(
        &self,
        work: &mut DropStack<'a>,
        budget: &mut usize,
        pair: [Value; 2],
    ) -> InterpreterResult<()> {
        let remaining = remaining_drop_work(*budget, 2)?;
        match self {
            Self::Empty => {}
            Self::One { index, action } => {
                reserve_drop_slots(work, 1)?;
                work.push(DropWork::Value(pair[*index], action.clone()));
            }
            Self::Both(actions) => {
                reserve_drop_slots(work, 2)?;
                // Validation pushes key first. Execution pushes in reverse
                // order so a key destructor still precedes its value.
                for i in if REVERSE { [1, 0] } else { [0, 1] } {
                    work.push(DropWork::Value(pair[i], actions[i].clone()));
                }
            }
        }
        *budget = remaining;
        Ok(())
    }
}

fn validate_list_elements<'a>(
    state: &InterpreterState,
    work: &mut DropStack<'a>,
    budget: &mut usize,
    binding: &WorkPlan<'a>,
    list: super::list_storage::OwnedElements<'_, '_>,
) -> InterpreterResult<()> {
    *budget = remaining_drop_work(*budget, 1)?; // final owner release
    let values = list.values();
    if matches!(list.element.as_ref(), CleanupPlan::Text) {
        // Text is a leaf. Validate under the same immutable heap loan in
        // pop order. Charge even empty words before reporting any bad one.
        *budget = remaining_drop_work(*budget, values.len())?;
        for value in values.rev() {
            typed_drop_fields(state, value, list.element.as_ref())?;
        }
        return Ok(());
    }
    let element = binding.element(list.element);
    for value in values {
        push_drop_work(work, DropWork::Value(value, element.clone()), budget)?;
    }
    Ok(())
}

fn queue_list_drop<'a>(
    work: &mut DropStack<'a>,
    budget: &mut usize,
    binding: &WorkPlan<'a>,
    owner: Value,
    generation: u32,
    list: super::list_storage::OwnedElements<'_, '_>,
) -> InterpreterResult<()> {
    let values = list.values();
    if matches!(list.element.as_ref(), CleanupPlan::Text) {
        // Each slot still consumes one unit of fuel. Nothing can be
        // detached before the complete prefix has been staged.
        let remaining = remaining_drop_work(*budget, values.len() + 1)?;
        let mut words = smallvec::SmallVec::new();
        for word in values {
            if word.is_unit() || word.is_small_string() { continue; }
            reserve_drop_slots(&mut words, 1)?;
            words.push(word);
        }
        reserve_drop_slots(work, 1 + usize::from(!words.is_empty()))?;
        *budget = remaining;
        work.push(DropWork::Free { owner, generation });
        if !words.is_empty() {
            work.push(DropWork::TextBatch(words));
        }
        return Ok(());
    }
    // Nontrivial elements occupy complete Value slots in a checked byte
    // extent, so one additional owner visit always fits in usize.
    reserve_drop_work(work, values.len() + 1, budget)?;
    let element = binding.element(list.element);
    work.push(DropWork::Free { owner, generation });
    // Stack order runs the last initialized element first, then the owner.
    for value in values {
        work.push(DropWork::Value(value, element.clone()));
    }
    Ok(())
}

fn callable_drop_values(state: &InterpreterState, owner: heap::CallableOwner)
    -> InterpreterResult<verum_common::List<(Value, crate::drop_plan::DropPlan)>>
{
    let values = state.heap.callable_capture_values(owner)?;
    let types = state.heap.callable_capture_types(owner)?;
    let mut fields = verum_common::List::new();
    fields.try_reserve_exact(types.len()).map_err(|_| InterpreterError::InvalidOperand {
        message: "cannot allocate callable destruction workspace".into(),
    })?;
    for (value, ty) in values.into_iter().zip(types) {
        let plan = crate::drop_plan::build(&state.module, ty).map_err(|message| InterpreterError::InvalidOperand {
            message: message.into_string(),
        })?;
        fields.push((value, plan));
    }
    Ok(fields)
}

pub(super) fn validate_typed_drop(state: &InterpreterState, value: Value, plan: &crate::drop_plan::DropPlan)
    -> InterpreterResult<()>
{
    use crate::drop_plan::DropPlan;
    let mut work = DropStack::new();
    let mut budget = state.config.typed_copy_limits.max_work;
    push_drop_work(&mut work, DropWork::Value(value, WorkPlan::Borrowed(plan)), &mut budget)?;
    // Charge even a no-op root before taking this exit.
    if empty_drop(value, plan) { return Ok(()); }
    struct SeenAddrs {
        first: Option<usize>,
        rest: Option<heap::AddrSet>,
    }
    impl SeenAddrs {
        #[inline]
        fn new() -> Self {
            Self { first: None, rest: None }
        }
        #[inline]
        fn insert(&mut self, addr: usize) -> bool {
            match self.first {
                None => {
                    self.first = Some(addr);
                    true
                }
                Some(first) if first == addr => false,
                Some(first) => {
                    let set = self.rest.get_or_insert_with(|| {
                        let mut s = heap::AddrSet::default();
                        s.insert(first);
                        s
                    });
                    set.insert(addr)
                }
            }
        }
    }
    let mut cells = SeenAddrs::new();
    let mut callables = verum_common::Set::new();
    while let Some(DropWork::Value(value, binding)) = work.pop() {
        let plan = binding.plan();
        if empty_drop(value, plan) { continue; }
        if let DropPlan::Callable { signature } = plan {
            if let Some(owner) = state.heap.validate_callable(&state.module, value, signature)? {
                // Multiple handles share one environment. Its capture storage
                // is checked once; execution releases each handle separately.
                if callables.insert(owner) {
                    for (value, plan) in callable_drop_values(state, owner)?.into_iter().rev() {
                        push_drop_work(&mut work, DropWork::Value(value, WorkPlan::generated(plan)), &mut budget)?;
                    }
                }
            }
            continue;
        }
        if let Some((payload, element)) = super::wrapper_runtime::cell_drop_payload(state, value, plan)? {
            if !cells.insert(value.as_ptr::<Value>() as usize) {
                return Err(InterpreterError::InvalidOperand {
                    message: "two exclusive owners refer to one Heap cell".into(),
                });
            }
            push_drop_work(&mut work, DropWork::Value(payload, WorkPlan::generated(element)), &mut budget)?;
            continue;
        }
        if let Some(list) = super::list_storage::OwnedElements::resolve(state, value, plan)? {
            if !cells.insert(value.as_ptr::<Value>() as usize) {
                return Err(InterpreterError::InvalidOperand {
                    message: "two exclusive owners refer to one List storage allocation".into(),
                });
            }
            if matches!(plan, DropPlan::Glue { .. })
                && !super::list_storage::canonical_list_fast_drop_eligible(
                    state, plan, value, &list, budget,
                )
            {
                continue;
            }
            validate_list_elements(state, &mut work, &mut budget, &binding, list)?;
            continue;
        }
        if let Some(entry) = super::flat_map::entry_plans(state, value, plan)? {
            let table = super::flat_map::FlatMap::checked(state, value)?;
            if !cells.insert(value.as_ptr::<u8>() as usize)
                || table.backing_address().is_some_and(|address| !cells.insert(address))
            {
                return Err(InterpreterError::InvalidOperand {
                    message: "two exclusive owners refer to one Map allocation".into(),
                });
            }
            // The detached table still owns a header after the final entry.
            budget = remaining_drop_work(budget, 1)?;
            let mut occupied = 0;
            let entry = BucketDrop::prepare(entry);
            for pair in table.occupied() {
                entry.queue::<false>(&mut work, &mut budget, pair)?;
                occupied += 1;
            }
            if occupied != table.len {
                return Err(InterpreterError::Panic { message: "Map live entry count disagrees with its backing".into() });
            }
            continue;
        }
        if let Some(DropFields { payload, variant, count }) = typed_drop_fields(state, value, plan)? {
            // Execution needs one final owner-release work item in addition to
            // its field visits. Refuse the same budget before consuming input.
            budget = remaining_drop_work(budget, 1)?;
            for index in (0..count).rev() {
                // SAFETY: typed_drop_fields checked the complete declared extent.
                let component = unsafe { payload.add(index).read() };
                push_drop_work(&mut work, DropWork::Value(component, binding.child(variant, index)), &mut budget)?;
            }
        }
    }
    Ok(())
}

pub(super) enum DropFailure {
    Thrown(Value),
    Panic(InterpreterError),
}

pub(super) fn finish_drop_dispatch(
    state: &mut InterpreterState,
    pending: Option<super::super::super::state::PendingException>,
    dropped: InterpreterResult<Option<DropFailure>>,
) -> InterpreterResult<DispatchResult> {
    if let Some(original) = pending {
        super::exceptions::discard_unread_panic(state)?;
        state.current_exception = Some(original);
        let _ = dropped?;
        return Ok(DispatchResult::Continue);
    }
    match dropped? {
        None => Ok(DispatchResult::Continue),
        Some(DropFailure::Panic(error)) => Err(error),
        Some(DropFailure::Thrown(value)) => {
            super::exceptions::dispatch_thrown_value(state, value)
        }
    }
}

pub(super) fn execute_typed_drop(
    state: &mut InterpreterState,
    value: Value,
    plan: &crate::drop_plan::DropPlan,
) -> InterpreterResult<()> {
    match execute_drop_plan(state, value, plan, false)? {
        None => Ok(()),
        Some(DropFailure::Panic(error)) => Err(error),
        Some(DropFailure::Thrown(thrown)) => {
            Err(super::exceptions::unhandled_throw_error(state, thrown))
        }
    }
}

pub(super) fn execute_typed_drop_dispatch(
    state: &mut InterpreterState,
    value: Value,
    plan: &crate::drop_plan::DropPlan,
) -> InterpreterResult<DispatchResult> {
    let pending = state.current_exception.take();
    let dropped = execute_drop_plan(state, value, plan, pending.is_some());
    finish_drop_dispatch(state, pending, dropped)
}

fn execute_drop_plan(
    state: &mut InterpreterState,
    value: Value,
    plan: &crate::drop_plan::DropPlan,
    unwinding: bool,
) -> InterpreterResult<Option<DropFailure>> {
    use crate::drop_plan::DropPlan;
    let mut work = DropStack::new();
    let mut budget = state.config.typed_copy_limits.max_work;
    let mut first_failure: Option<DropFailure> = None;
    push_drop_work(&mut work, DropWork::Value(value, WorkPlan::Borrowed(plan)), &mut budget)?;
    while let Some(item) = work.pop() {
        let (value, binding) = match item {
            DropWork::Value(value, plan) => (value, plan),
            DropWork::TextBatch(mut words) => {
                while let Some(word) = words.pop() {
                    super::text_storage::TextStorage::checked(state, word)?.destroy(state)?;
                }
                continue;
            }
            DropWork::Field { owner, generation, offset, plan } => {
                let pointer = live_drop_owner(state, owner, generation)?;
                // SAFETY: the exact generation still owns this header. The
                // complete field extent is rechecked after preceding callbacks.
                let bytes = unsafe { (*pointer).size as usize };
                if offset.checked_add(std::mem::size_of::<Value>()).is_none_or(|end| end > bytes) {
                    return Err(InterpreterError::Panic {
                        message: "typed destruction field extent changed during cleanup".into(),
                    });
                }
                let value = unsafe {
                    let slot = pointer.cast::<u8>().add(heap::OBJECT_HEADER_SIZE + offset).cast::<Value>();
                    std::mem::replace(&mut *slot, Value::unit())
                };
                (value, plan)
            }
            DropWork::Free { owner, generation } => {
                release_drop_owner(state, owner, generation)?;
                continue;
            }
            DropWork::FreeMap(receipt) => {
                receipt.retire(state)?;
                continue;
            }
        };
        let plan = binding.plan();
        if empty_drop(value, plan) { continue; }
        if matches!(plan, DropPlan::TensorStorage) {
            let owner = state.heap.tensor_owner(value)?;
            // SAFETY: this slot transfers the validated tensor lease to its destructor.
            unsafe { owner.retire_tensor() };
            continue;
        }
        if matches!(plan, DropPlan::Text) {
            if !value.is_small_string() {
                super::text_storage::TextStorage::checked(state, value)?.destroy(state)?;
            }
            continue;
        }
        if let DropPlan::Callable { signature } = plan {
            if let Some(owner) = state.heap.validate_callable(&state.module, value, signature)? {
                if state.heap.callable_is_last_owner(owner)? {
                    let fields = callable_drop_values(state, owner)?;
                    for (value, plan) in fields.into_iter().rev() {
                        push_drop_work(&mut work, DropWork::Value(value, WorkPlan::generated(plan)), &mut budget)?;
                    }
                }
                // Captured owners have been transferred to the explicit work
                // list; retire the final environment before invoking user Drop.
                state.heap.release_callable(owner)?;
            }
            continue;
        }
        if let Some((payload, element)) = super::wrapper_runtime::cell_drop_payload(state, value, plan)? {
            // Retire all borrows before invoking the payload's destructor.
            super::ffi_extended::cbgr_user_deallocate(state, value.as_ptr::<Value>() as i64);
            push_drop_work(&mut work, DropWork::Value(payload, WorkPlan::generated(element)), &mut budget)?;
            continue;
        }
        if super::list_storage::take_owned_elements(state, value, plan, budget, |generation, list| {
            queue_list_drop(&mut work, &mut budget, &binding, value, generation, list)
        })? {
            continue;
        }
        if let Some(entry) = super::flat_map::entry_plans(state, value, plan)? {
            super::flat_map::take_entries(state, value, |receipt, table| {
                push_drop_work(&mut work, DropWork::FreeMap(receipt), &mut budget)?;
                let entry = BucketDrop::prepare(entry);
                // Preserve the existing execution shortcut for a completely
                // inert table. Validation still counted every occupied pair.
                if !matches!(entry, BucketDrop::Empty) {
                    for pair in table.occupied().rev() {
                        entry.queue::<true>(&mut work, &mut budget, pair)?;
                    }
                }
                Ok(())
            })?;
            continue;
        }
        if let DropPlan::Glue { owner, function, type_args, .. } = plan {
            typed_drop_fields(state, value, plan)?;
            // SAFETY: the declared receiver and its complete extent were validated above.
            let generation = unsafe { (*value.as_ptr::<heap::ObjectHeader>()).generation };
            let pending = super::list_storage::PendingBuffer::capture(state, value, *function);
            let result = super::super::call_function_sync_preserving_throw(
                state,
                *function,
                &[value],
                type_args,
                !unwinding && first_failure.is_none(),
            );
            // The method borrows self. The owning drop retires its outer storage
            // after the call, including when the destructor raises an exception.
            let detached = matches!(&result, Ok(super::super::SyncFrameOutcome::Returned(_)))
                && super::memory_collections::Locals::detached_header(state, value);
            if !detached
                && let Some(buffer) = pending
                && matches!(&result, Ok(super::super::SyncFrameOutcome::Returned(_)))
            {
                live_drop_owner(state, value, generation)?;
                buffer.finish(state);
            }
            release_drop_owner(state, value, generation)?;
            super::memory_collections::Locals::complete_detach(state, value, detached);
            match result {
                Ok(super::super::SyncFrameOutcome::Returned(_)) => {}
                Ok(super::super::SyncFrameOutcome::Thrown(thrown)) => {
                    if !unwinding && first_failure.is_none() {
                        first_failure = Some(DropFailure::Thrown(thrown));
                        continue;
                    }
                    let name = state.module.display_type_ref(&crate::TypeRef::Concrete(*owner));
                    let formatted = super::super::format_value_for_print(state, thrown);
                    state.writeln_stderr(&format!(
                        "Exception in Drop for {name} during unwind: {formatted}"
                    ));
                }
                Err(error) => {
                    if super::panic_runtime::panic_class_message(&error).is_none() {
                        return Err(error);
                    }
                    // The remaining fields and the enclosing allocation are still
                    // owned by this plan when a field's destructor raises.
                    if !unwinding && first_failure.is_none() {
                        first_failure = Some(DropFailure::Panic(error));
                        continue;
                    }
                    let name = state.module.display_type_ref(&crate::TypeRef::Concrete(*owner));
                    state.writeln_stderr(&format!(
                        "Exception in Drop for {name} during unwind: {error}"
                    ));
                }
            }
        } else if let Some(DropFields { payload, variant, count }) = typed_drop_fields(state, value, plan)? {
            let pointer = value.as_ptr::<heap::ObjectHeader>();
            // SAFETY: typed_drop_fields established this complete live owner.
            let generation = unsafe { (*pointer).generation };
            let offset = payload as usize - pointer as usize - heap::OBJECT_HEADER_SIZE;
            push_drop_work(&mut work, DropWork::Free { owner: value, generation }, &mut budget)?;
            for index in (0..count).rev() {
                // Move a field only when its own destructor starts. Earlier
                // fields may still observe later siblings through live borrows.
                push_drop_work(&mut work, DropWork::Field { owner: value, generation,
                    offset: offset + index * std::mem::size_of::<Value>(), plan: binding.child(variant, index) }, &mut budget)?;
            }
        }
    }
    Ok(first_failure)
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/drop_work.rs"]
mod drop_work;

/// DropRef (0x77) - Drop a value/reference.
///
/// If the value has a user-defined Drop implementation, calls the drop method first.
/// Then bumps the CBGR generation for the register slot, invalidating any
/// references that captured the old generation. For CBGR heap allocations,
/// also bumps the generation in the AllocationHeader.
///
/// The drop implementation works as follows:
/// 1. First call: if value has Drop impl, set up drop call, clear register, return Continue
/// 2. Drop function executes and returns to this instruction
/// 3. Second call: register is now unit (cleared), skip drop call, do CBGR cleanup
pub(in super::super) fn handle_drop_ref(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let src = read_reg(state)?;
    // ARCHIVE-TYPE-GLUE-IDS-1 hardening: DropRef's drop-glue /
    // pending-drop machinery re-executes THIS instruction by rewinding
    // the pc.  The encoded size is opcode(1) + reg operand — 1 byte
    // for r0-r127, 2 bytes for r128+ (see `encoding::encode_reg`).
    // The rewind was hard-coded `2`, which for a wide-reg DropRef
    // landed the pc on the LAST byte of its own encoding and decoded
    // garbage from there.  Latent while imported-type glue ids were
    // cleared (user-module Drop types rarely sit above r127); real
    // stdlib glue activates the path in large frames too.
    let dropref_len: u32 = if src.0 < 128 { 2 } else { 3 };
    let mut val = state.get_reg(src);

    // If the source register is already cleared (unit), check for pending field drops
    if val.is_unit() && !state.pending_drops.is_empty() {
        // SAFETY: is_empty() check above guarantees pop() returns Some
        val = match state.pending_drops.pop() {
            Some(v) => v,
            None => return Ok(DispatchResult::Continue),
        };
        // DEBUG: eprintln!("[DEBUG DropRef] Processing pending field drop: {:?}", val);
    }

    if val.is_regular_ptr()
        && let Some(element) = state.heap_cell_elements.get(&(val.as_ptr::<Value>() as usize))
    {
        let binding = super::flat_drop::PayloadPlan::resolve(
            &mut state.drop_plans, &state.module, element,
        )?;
        validate_reference(state, val)?;
        // SAFETY: the constructor issued this witness for its initialized Value slot.
        let payload = unsafe { val.as_ptr::<Value>().read() };
        validate_typed_drop(state, payload, binding.plan())?;
        retire_typed_slot(state, src);
        cbgr_user_deallocate(state, val.as_ptr::<Value>() as i64);
        return execute_typed_drop_dispatch(state, payload, binding.plan());
    }
    if let Some(signature) = state.heap.owned_callable_signature(&state.module, val)? {
        let plan = crate::drop_plan::DropPlan::Callable { signature };
        validate_typed_drop(state, val, &plan)?;
        retire_typed_slot(state, src);
        return execute_typed_drop_dispatch(state, val, &plan);
    }

    // Check for user-defined Drop implementation on heap objects with ObjectHeader
    // Use is_regular_ptr() to exclude generators, ThinRefs, and other special pointer types
    if val.is_regular_ptr() {
        let obj_ptr = val.as_ptr::<u8>();

        // Only check standard heap objects (not CBGR allocations which have 32-byte AllocationHeader)
        let is_cbgr_alloc = state
            .cbgr_allocations
            .contains(&(obj_ptr as usize).wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize));

        if !is_cbgr_alloc && state.heap.contains(obj_ptr.cast::<heap::ObjectHeader>()) {
            // Standard heap objects: the pointer points directly to the ObjectHeader
            // (see handle_new which stores obj.as_ptr() - the header pointer)
            let header_ptr = obj_ptr;

            // SAFETY: exact heap membership establishes the header. A regular
            // pointer can also be an interior Value slot; those references
            // skip object dispatch and reach register cleanup below (T0379).
            let type_id = unsafe { (*obj_ptr.cast::<heap::ObjectHeader>()).type_id };

            // **SHARED-STRONGCOUNT-1 (drop leg)** — Shared<T> binding
            // drop decrements the strong count that `clone` bumped.
            // DropRef is emitted once per user BINDING (not per alias
            // temp), so binding-granularity decrement mirrors the
            // source-level `Drop for Shared` semantics.  Saturates at
            // zero — the repr keeps the allocation alive for the
            // interpreter heap to reclaim, matching `into_inner`'s
            // no-hard-free policy.
            //
            // **T1205 — THE COUNT IS TWO HOPS AWAY, and this leg wrote
            // one.**  The comment here used to say the runtime repr is
            // `[refcount:i64][value]`, and the code matched the comment:
            // it decremented slot 0 of the CARRIER.  Measured 2026-09-06,
            // that slot is `ptr`, an Int-tagged bridge address, and the
            // counts live in the extent it addresses:
            //
            //     carrier  [ptr][generation][epoch]     24B heap object
            //     extent   [strong][weak][value]        24B bridge block
            //
            // So the decrement wrote `ptr - 1` into `ptr`.  The symptom
            // was `13-channels` panicking with `field index 6 … exceeds
            // object data size 24 type_id=520 type='Shared'` seven
            // hundred instructions later, when the read path refused a
            // misaligned address and handed `GetF` the unpeeled carrier.
            // Located by watching every carrier's slot 0 at every
            // instruction: `core.async.channel.bounded@pc=203 op=0x77`,
            // delta exactly -1.
            //
            // A DECLINED PEEL WRITES NOTHING.  The old code could not
            // decline — it wrote wherever slot 0 was — which is why a
            // stale layout stayed silent for as long as it did.
            if type_id == crate::types::TypeId::SHARED {
                if let Ok(extent) = shared_extent_base(state, obj_ptr) {
                    // SAFETY: `shared_extent_base` bounded the extent
                    // against the interpreter's own allocation index.
                    let strong = unsafe { (*extent).as_i64() };
                    if strong > 0 {
                        unsafe {
                            *extent = Value::from_i64(strong - 1);
                        }
                    }
                }
                // Continue through register generation/clear after this one
                // owned drop, including when the checked carrier is refused.
            }

            if type_id == TypeId::TENSOR && let Ok(owner) = state.heap.tensor_owner(val) {
                // SAFETY: this owning DropRef was validated against the issuing heap.
                unsafe { owner.retire_tensor() };
            }

            // ARCHIVE-TYPE-GLUE-IDS-1: resolve the descriptor BY ID
            // (`type_index_by_id`), never positionally.  Descriptor ids
            // are not positional in `module.types` (well-known-id
            // backfills shift them), so the old
            // `types[type_id - FIRST_USER]` indexing resolved the WRONG
            // descriptor — latent while imported-type glue was cleared
            // (every wrong hit had `drop_fn == None`), loud once real
            // glue ids are live: a CfgPredicate drop dispatched
            // `PosixTerminal.drop` (whatever descriptor owned the
            // coincident POSITION) and null-deref'd on foreign layout.
            //
            // SEMANTIC-band gate: ids in
            // [`FIRST_SEMANTIC`, `LAST_SEMANTIC`] (List/Map/Heap/
            // Shared/…) are NATIVE interpreter representations — the
            // runtime heap owns their buffers and their layout is NOT
            // the stdlib record layout the imported descriptor
            // describes.  Dispatching the stdlib record drop glue over
            // a native object reads/writes record offsets into the
            // native layout (observed: `List.drop`'s
            // `clear`+`free_buffer` over a native LIST object →
            // libmalloc "pointer being freed was not allocated" abort).
            // The codegen allocator provably never places USER types in
            // this band (`alloc_type_id` skips it; asserted at
            // finalize), so gating the band excludes exactly the
            // native-representation set.  Their .vr `Drop` impls remain
            // meaningful for the self-hosted/AOT record layer only.
            let type_desc_idx = if !type_id.is_builtin() && !type_id.is_semantic_type()
            {
                state.module.type_index_by_id(type_id)
            } else {
                None
            };

            // DROP-GLUE-TYPEID-1 (runtime leg): layout-plausibility gate.
            // `is_regular_ptr()` cannot distinguish a heap-object BASE
            // pointer from an INTERIOR pointer (`&obj.field as *const T`
            // locals in baked stdlib bytecode — `AtomicU64.load`'s `ptr`)
            // or a stale pointer over reused memory.  For those, the
            // "header" read above is pointee DATA: a garbage `type_id`
            // word that can coincide with a real drop-carrying descriptor
            // (observed live: `RwLockWriteGuard.drop` executing against
            // Float bits → "method 'RwLock.release_write' not found on
            // receiver of runtime kind `Float`"; `Weak.drop` →
            // NullPointerAt; `WindowsCondvar.drop` → field-OOB on a fake
            // header with size=1).  The resolved-name guard below cannot
            // reject these — the foreign drop IS a genuine `.drop`.  The
            // discriminating fact is the header's `size` word: a REAL
            // allocation for the descriptor has an exact, enumerable size
            // (`ObjectHeader::layout_matches_descriptor`); garbage almost
            // never does.  Implausible → treat as no-descriptor and fall
            // through to the builtin CBGR cleanup, which operates on raw
            // bits.  The codegen twin fix stops emitting DropRef for
            // raw-pointer bindings at the source; this gate protects
            // bytecode baked BEFORE that fix and every other stale-pointer
            // route into DropRef.
            let type_desc_idx = type_desc_idx.filter(|idx| {
                let plausible = state
                    .module
                    .types
                    .get(*idx)
                    .zip(unsafe { heap::ObjectHeader::try_from_ptr(header_ptr) })
                    .map(|(desc, header)| header.layout_matches_descriptor(desc))
                    .unwrap_or(false);
                if !plausible && crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceDropfn) {
                    let tn = state
                        .module
                        .types
                        .get(*idx)
                        .and_then(|td| state.module.strings.get(td.name))
                        .unwrap_or("?");
                    let hdr_size = unsafe { heap::ObjectHeader::try_from_ptr(header_ptr) }
                        .map(|h| h.size)
                        .unwrap_or(u32::MAX);
                    eprintln!(
                        "[DROPFN] LAYOUT-REJECT type='{}' (id={}) header_size={} — implausible drop target, builtin cleanup",
                        tn, type_id.0, hdr_size
                    );
                }
                plausible
            });

            // SYNTHESIS with main's independent TYPE-ID-COLLISION-3 fix
            // (net-conformance lineage): even a correctly-indexed
            // descriptor can carry a STALE drop_fn on the lazy run-path
            // (finalize_module_from_state sets it by name but never
            // remaps to the contiguous module id). Every genuine Drop
            // impl registers as `<Type>.drop`, so a resolved drop_fn
            // whose name is not a drop is a mis-resolution: skip it and
            // fall through to builtin cleanup rather than execute
            // arbitrary code. (The loader-side remap-or-clear makes
            // this a belt-and-braces guard on the archive path; the
            // run-path load is the one it still protects.)

            // Look up TypeDescriptor to find drop_fn
            // Extract all needed values before any mutable operations to avoid borrow conflicts
            let drop_info = type_desc_idx
                .and_then(|type_idx| state.module.types.get(type_idx))
                .and_then(|type_desc| type_desc.drop_fn)
                .and_then(|raw_drop_fn_id| {
                    let drop_fn_id = state.module.resolved_function_id(raw_drop_fn_id).0;
                    state
                        .module
                        .functions
                        .get(drop_fn_id as usize)
                        .and_then(|func| {
                            let name =
                                state.module.strings.get(func.name).unwrap_or("");
                            if name == "drop" || name.ends_with(".drop") {
                                Some((
                                    drop_fn_id,
                                    func.register_count,
                                    func.bytecode_offset,
                                ))
                            } else {
                                None
                            }
                        })
                });

            if let Some((drop_fn_id, reg_count, _bytecode_offset)) = drop_info {
                if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceDropfn) {
                    let tn = if let Some(type_idx) = type_desc_idx {
                        state
                            .module
                            .types
                            .get(type_idx)
                            .and_then(|td| state.module.strings.get(td.name))
                            .unwrap_or("?")
                    } else {
                        "<builtin>"
                    };
                    let dfn = state
                        .module
                        .functions
                        .get(drop_fn_id as usize)
                        .and_then(|f| state.module.strings.get(f.name))
                        .unwrap_or("?");
                    eprintln!(
                        "[DROPFN] type='{}' (id={}) drop_fn_id={} resolves_to='{}'",
                        tn, type_id.0, drop_fn_id, dfn
                    );
                }
                // Set return_pc to the CURRENT DropRef instruction.
                // After drop() returns, we'll re-execute DropRef with a cleared register.
                // Subtract the instruction size to re-execute this instruction
                // (DropRef encoding: opcode(1) + reg(1 or 2) — see dropref_len above)
                let current_pc = state.pc();
                let return_pc = current_pc.saturating_sub(dropref_len);
                let caller_base = state.reg_base();

                // Push a new frame for the drop call
                let func_id = crate::module::FunctionId(drop_fn_id);
                let new_base = state
                    .call_stack
                    .push_frame(func_id, reg_count, return_pc, src)?;
                state.registers.push_frame(reg_count);

                // Set r0 to the value being dropped (as &mut self)
                // Use new_base to set the register in the new frame
                state.registers.set(new_base, Reg(0), val);

                // Clear the source register in caller's frame AFTER setting up r0 in callee
                // This prevents infinite loops when DropRef re-executes
                state.registers.set(caller_base, src, Value::unit());

                // Set PC to 0 (start of function)
                // The bytecode_offset is used internally when reading bytes
                state.set_pc(0);
                state.record_call();

                // Return Continue to execute the drop function
                // When it returns, DropRef will re-execute but val will be unit
                return Ok(DispatchResult::Continue);
            } else {
                // No drop_fn for this type, but check if it has fields with Drop impls
                // This handles structs like StructWithTrackers whose fields have Drop
                {
                    // Id-correct resolution here too (see the drop_info
                    // comment above) — the outer type AND each field's
                    // type must resolve by descriptor id, not position.
                    // Clone the field list out so the immutable borrow of
                    // `state.module` ends before the drop dispatch below.
                    let fields: Vec<crate::types::FieldDescriptor> = type_desc_idx
                        .and_then(|type_idx| state.module.types.get(type_idx))
                        .map(|td| td.fields.iter().cloned().collect())
                        .unwrap_or_default();
                    if !fields.is_empty() {
                        // Check each field for droppable types
                        for (slot, field) in fields.iter().enumerate() {
                            // Interpreter records use contiguous Value slots,
                            // just like New/SetF/GetF. Descriptor offsets may
                            // describe another layout and are not slot addresses.
                            // Get the field type ID
                            // ABI erasure may turn an owned field into PTR, or
                            // a reference into its referent. Only the original
                            // declaration establishes an owned component.
                            let field_type_id = match &field.declaration_type {
                                Some(crate::types::TypeRef::Concrete(tid)) => Some(*tid),
                                _ => None,
                            };

                            if let Some(ftid) = field_type_id
                                && !ftid.is_builtin() && !ftid.is_semantic_type()
                            {
                                let has_drop = state
                                    .module
                                    .type_index_by_id(ftid)
                                    .and_then(|i| state.module.types.get(i))
                                    .map(|fd| fd.drop_fn.is_some())
                                    .unwrap_or(false);

                                if has_drop {
                                    // Read the field value from the struct
                                    // Struct layout: [ObjectHeader][field0][field1][...]
                                    let field_ptr = unsafe {
                                        obj_ptr
                                            .add(heap::OBJECT_HEADER_SIZE + slot * std::mem::size_of::<Value>())
                                            as *const Value
                                    };
                                    let field_val = unsafe { *field_ptr };
                                    // DEBUG: eprintln!("[DEBUG DropRef] Queueing field '{}' for drop: {:?}",
                                    //  state.module.strings.get(field.name).unwrap_or("?"), field_val);
                                    state.pending_drops.push(field_val);
                                }
                            }
                        }

                        // If we queued any pending drops, process the first one now
                        if !state.pending_drops.is_empty() {
                            // Clear the original register to prevent re-processing
                            state.set_reg(src, Value::unit());

                            // Re-run DropRef to process the pending drops
                            let current_pc = state.pc();
                            state.set_pc(current_pc.saturating_sub(dropref_len));
                            return Ok(DispatchResult::Continue);
                        }
                    }
                }
            }
        }
    }

    // Handle tuple drops - iterate through elements and drop each
    // Use is_regular_ptr() to exclude generators, ThinRefs, and other special pointer types
    if val.is_regular_ptr() {
        let obj_ptr = val.as_ptr::<u8>();
        let is_cbgr_alloc = state
            .cbgr_allocations
            .contains(&(obj_ptr as usize).wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize));

        if !is_cbgr_alloc
            && state.heap.contains(obj_ptr.cast::<heap::ObjectHeader>())
            && let Some(header) = unsafe { heap::ObjectHeader::try_from_ptr(obj_ptr) }
            && header.type_id == TypeId::TUPLE
        {
            // Exact heap ownership establishes the TUPLE header, matching
            // the user-defined-Drop branch above. Interior references never
            // enter this object-layout path. Tuple
            // layout: [ObjectHeader][elem0][elem1][elem2]…
            let elem_count = header.size as usize / std::mem::size_of::<Value>();
            let data_ptr = unsafe { obj_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

            // Queue elements in REVERSE order so that after LIFO processing,
            // they're dropped in forward order (element 0 first, then 1, etc.)
            for i in (0..elem_count).rev() {
                let elem = unsafe { *data_ptr.add(i) };
                if elem.is_ptr() && !elem.is_nil() {
                    state.pending_drops.push(elem);
                }
            }

            // If we queued any pending drops, process them
            if !state.pending_drops.is_empty() {
                state.set_reg(src, Value::unit());
                let current_pc = state.pc();
                state.set_pc(current_pc.saturating_sub(dropref_len));
                return Ok(DispatchResult::Continue);
            }
        }
    }

    // For CBGR heap allocations (pointer to data after AllocationHeader),
    // bump the generation in the header to invalidate references.
    // Layout: [size:4][align:4][generation:4][epoch:2][caps:2][type_id:4][flags:4][reserved:8]
    //
    // **Owned-vs-borrowed discrimination** (closes task #121 `&Text`
    // return-ref class).  Pre-fix this branch gated on `val.is_ptr()`,
    // which returns `true` for ANY TAG_POINTER value — including
    // ThinRef and FatRef (CBGR borrowed references that encode the
    // referent's address in the 48-bit payload, NOT a real heap
    // address).  When DropRef ran on a borrowed-ref register at
    // method return (e.g. `self: &PanicInfo` going out of scope at
    // the end of `PanicInfo.message()`), `val.as_ptr::<u8>() - 32`
    // happened to map to the underlying allocation's header — the
    // bump fired, the caller's `msg = info.message()` ref recorded
    // gen N, the next deref saw gen N+1, and the runtime panicked
    // with "CBGR use-after-free detected: expected generation N,
    // found N+1" on legitimate borrow lifetimes.
    //
    // The fundamental rule: only OWNED values bump the generation
    // when dropped.  Borrowed refs (ThinRef / FatRef) have their
    // own register-slot generation counter (bumped at line ~725
    // below via `registers.bump_generation`) — they MUST NOT touch
    // the AllocationHeader's generation, which belongs to the
    // owning value.  `is_regular_ptr` is the canonical predicate
    // for "owned heap pointer, not a special-tagged ref" — bit 47
    // distinguishes the two ranges per the NaN-box layout
    // documented at `value.rs:1000-1008`.
    if val.is_regular_ptr() {
        let data_ptr = val.as_ptr::<u8>() as usize;
        let header_addr =
            data_ptr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
        if state.cbgr_allocations.contains(&header_addr) {
            state.heap.revoke_projections(data_ptr);
            // Retire the allocation identity and set FREED in its header.
            // Field offsets and the FREED bit value live in
            // `verum_common::{layout, cbgr::flags}`.
            unsafe {
                let gen_ptr = (header_addr
                    + verum_common::layout::ALLOCATION_HEADER_GENERATION_OFFSET as usize)
                    as *mut u32;
                *gen_ptr = verum_common::cbgr::GEN_UNALLOCATED;
                let flags_ptr = (header_addr
                    + verum_common::layout::ALLOCATION_HEADER_FLAGS_OFFSET as usize)
                    as *mut u32;
                *flags_ptr |= verum_common::cbgr::flags::FREED;
            }
            // Advance global epoch on deallocation
            state.heap.advance_epoch();
        }
    }

    // Bump the register slot generation to invalidate register-based references
    let abs_index = state.registers.physical_slot(state.reg_base() + u32::from(src.0));
    state.registers.bump_generation(abs_index);

    // Clear the register
    state.set_reg(src, Value::unit());
    Ok(DispatchResult::Continue)
}

/// CbgrExtended (0x78) - Extended CBGR (Capability-Based Generational References) operations.
///
/// Format: `[0x78] [sub_opcode:u8] [operands...]`
///
/// Sub-opcode categories:
/// - 0x00-0x0F: Slice and Interior References
/// - 0x10-0x1F: Capability Operations
/// - 0x20-0x2F: Generation and Epoch Operations
/// - 0x30-0x3F: Reference Conversion
/// - 0x40-0x4F: Debug and Introspection
///
/// Note: The interpreter provides simplified implementations for these operations.
/// The AOT compiler generates optimized code with full CBGR semantics.
/// SLICE-REP-UNIFY-1 (#51 runtime leg 2): THE canonical constructor of
/// a slice value over a runtime container. Verum's slice representation
/// is the FatRef (`{data_ptr, len, reserved=elem_size}`); the historic
/// `as_slice` identity-cast intercept leaked raw LIST pointers into
/// slice positions, forking the representation — `&xs[..]` produced a
/// FatRef while `xs.as_slice()` produced a List ptr, and every
/// FatRef-only consumer (slice_subslice, split_at) either crashed or
/// silently no-op'd on the latter.
///
/// Accepts: an existing FatRef / BYTE_SLICE view (identity — already
/// canonical), a LIST / BYTE_LIST heap object (follows `backing_ptr`
/// to the element data), or a typed raw array (U8/U16/U32/U64 —
/// element data starts after the header; stride recorded in
/// `reserved`). Anything else → None (caller decides the fallback).
pub(in super::super) fn container_to_slice_fat_ref(
    state: &crate::interpreter::InterpreterState,
    src: Value,
) -> Option<Value> {
    if src.is_fat_ref() || heap::value_as_byte_slice(&src).is_some() {
        return Some(src);
    }
    container_slice_descriptor(state, src).map(Value::from_fat_ref)
}

/// The descriptor authority shared by whole-container and sub-slice borrows.
/// Keep it unboxed until the final slice is known: a sub-slice must not allocate
/// a second, unused entry in the global FatRef table for its whole source.
fn container_slice_descriptor(
    state: &crate::interpreter::InterpreterState,
    src: Value,
) -> Option<FatRef> {
    if src.is_fat_ref() {
        return Some(src.as_fat_ref());
    }
    if !src.is_regular_ptr() {
        return None;
    }
    let base_ptr = src.as_ptr::<u8>();
    let header = unsafe { heap::ObjectHeader::try_from_ptr(base_ptr) }?;
    let epoch = state.heap.current_epoch();
    match header.type_id {
        TypeId::LIST | TypeId::BYTE_LIST => {
            // Layout: [ObjectHeader][len: Value][cap: Value][backing_ptr: Value]
            let len =
                unsafe { *(base_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) }.as_i64();
            let backing_val = unsafe {
                *(base_ptr.add(heap::LIST_PTR_OFFSET) as *const Value)
            };
            let backing = state.heap.backing_view(value_as_addr(backing_val) as *mut u8);
            let data_ptr = if !backing.data.is_null() {
                backing.data
            } else if len == 0 {
                // Never-pushed list: no backing yet — a dangling-free
                // empty slice over the header edge is sound (len 0
                // forbids every deref).
                unsafe { base_ptr.add(heap::OBJECT_HEADER_SIZE) }
            } else {
                return None;
            };
            let mut fat_ref = FatRef::slice(
                data_ptr,
                0,
                epoch,
                Capabilities::MUT_EXCLUSIVE,
                len.max(0) as u64,
            );
            fat_ref.reserved = if header.type_id == TypeId::BYTE_LIST { 1 } else { 0 };
            Some(fat_ref)
        }
        element => {
            let (width, format) = if element == TypeId::ARRAY {
                (std::mem::size_of::<Value>(), 0)
            } else {
                let (width, float) = heap::typed_array_element_spec(element)?;
                (width, crate::array_storage::PackedElement { width, float }.format())
            };
            // SAFETY: a stamped inline array allocation contains its payload.
            let data = unsafe { base_ptr.add(heap::OBJECT_HEADER_SIZE) };
            let len = u64::from(header.size) / width as u64;
            let mut slice = FatRef::slice(data, header.generation, header.epoch, Capabilities::MUT_EXCLUSIVE, len);
            if state.heap.contains(base_ptr.cast()) {
                slice.offset = heap::OBJECT_HEADER_SIZE as u32;
            }
            slice.reserved = u32::from(format);
            Some(slice)
        }
    }
}

/// Keep the producing allocation's base offset and incarnation across reslicing.
fn fat_subslice(source: FatRef, start: usize, len: u64, allowed: Capabilities) -> InterpreterResult<FatRef> {
    validate_slice_range(start, len, source.len())?;
    let overflow = || InterpreterError::InvalidOperand { message: "slice byte offset overflow".into() };
    let offset = start.checked_mul(source.slice_element_size()).ok_or_else(overflow)?;
    let pointer = if offset == 0 {
        source.ptr()
    } else {
        if source.ptr().is_null() { return Err(InterpreterError::NullPointer); }
        // SAFETY: the source descriptor and checked range cover this byte offset.
        unsafe { source.ptr().add(offset) }
    };
    let mut result = FatRef::slice(pointer, source.generation(), source.epoch(),
        source.capabilities().intersect(&allowed), len);
    result.reserved = source.reserved;
    if source.offset != 0 {
        result.offset = (source.offset as usize).checked_add(offset)
            .and_then(|n| u32::try_from(n).ok()).ok_or_else(overflow)?;
    }
    Ok(result)
}

fn validate_slice_range(start: usize, len: u64, available: u64) -> InterpreterResult<()> {
    if start as u64 > available || len > available - start as u64 {
        return Err(InterpreterError::Panic {
            message: format!(
                "slice range start {} length {} exceeds source length {}",
                start, len, available
            ),
        });
    }
    Ok(())
}

/// Resolve the live view on every execution. The ordinary handler defines
/// the result for non-views. A prepared leaf must decline those operands.
pub(super) fn slice_length(state: &InterpreterState, operand: Value) -> InterpreterResult<Maybe<i64>> {
    let slice = super::cbgr_helpers::resolve_receiver_place(state, operand)?.value;
    if let Some(len) = state.heap.projection_len(slice)? {
        Ok(Some(len as i64))
    } else if slice.is_fat_ref() {
        Ok(Some(slice.as_fat_ref().len() as i64))
    } else {
        Ok(heap::value_as_byte_slice(&slice).map(|(_, len)| len as i64))
    }
}

pub(in super::super) fn handle_cbgr_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    dispatch_enveloped(state, cbgr_extended_body)
}

/// `CbgrExtended` sub-op arms. Invoked through
/// [`dispatch_enveloped`](super::envelope::dispatch_enveloped), which owns the
/// sub-op byte, the operand-length envelope and the pc reposition — an arm may
/// read any number of operands, and may `return` early, without desynchronising
/// the instruction stream.
/// Validate an unsafe caller-supplied ThinRef/FatRef structure. Both carriers
/// share the canonical ThinRef prefix: pointer, generation, and high16 epoch /
/// low16 capabilities. The allocation registry proves header lifetime before
/// the shared validator compares its identity and intersects current rights.
fn thin_ref_struct_check(state: &InterpreterState, ref_addr: i64, require_write: bool) -> bool {
    if ref_addr <= 0 {
        return false;
    }
    let addr = ref_addr as usize;
    // T0379: verify `addr` names at least `size_of::<ThinRef>()` readable bytes
    // inside a live CBGR bridge allocation before dereferencing. Without this
    // check, passing an arbitrary Int (e.g. 42) or a freed address segfaults.
    if bridge_extent_room(state, addr)
        .is_none_or(|room| room < std::mem::size_of::<crate::value::ThinRef>())
    {
        return false;
    }
    // SAFETY: `bridge_extent_room` proved a live, readable `ThinRef` prefix
    // resides at `addr`. Allocation-header lifetime is checked below.
    let reference = unsafe { (addr as *const crate::value::ThinRef).read_unaligned() };
    let required = if require_write { Capabilities::WRITE } else { Capabilities::READ };
    super::cbgr_helpers::bridge_reference_capabilities(state, reference)
        .is_ok_and(|capabilities| capabilities.0 & required == required)
}

fn cbgr_extended_body(
    state: &mut InterpreterState,
    sub_op_byte: u8,
) -> InterpreterResult<DispatchResult> {
    let sub_op = CbgrSubOpcode::from_byte(sub_op_byte);

    match sub_op {
        // ================================================================
        // Slice and Interior References (0x00-0x0F)
        // ================================================================
        Some(CbgrSubOpcode::RefListElement) => {
            let ([dst, list_reg, index_reg], access) =
                super::bytecode_io::read_operand(state, crate::encoding::decode_element_projection)?;
            let mut receiver = super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(list_reg))?;
            if access == crate::encoding::ElementProjectionAccess::Mutable {
                let required = Capabilities::READ | Capabilities::WRITE | Capabilities::EXCLUSIVE;
                if receiver.capabilities.0 & required != required {
                    return Err(InterpreterError::CapabilityDenied {
                        required: u64::from(required),
                        actual: u64::from(receiver.capabilities.0),
                    });
                }
            }
            receiver.capabilities = access.restrict(receiver.capabilities);
            let index = state.get_reg(index_reg).as_i64();
            if let Some(reference) = super::list_storage::project_element(state, &receiver, index)? {
                state.set_reg(dst, reference);
                return Ok(DispatchResult::Continue);
            }

            // T1684: a returned record/variant payload borrow addresses a
            // Value slot, not the collection header. Resolve the same carrier
            // as method/field receivers before inspecting its layout; a private
            // register/thin-only peel made len() and &values[index] disagree.
            // The shared authority follows register chains, then one value-cell
            // or ThinRef hop, and preserves bridge-allocation provenance.
            let list_val = receiver.value;
            // The shared resolver preserves a null ThinRef; this operation has
            // always refused it before attempting any container header read.
            if list_val.is_thin_ref() && state.heap.thin_ref(list_val)?.ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }

            // A managed packed range retains its allocation, offset and encoding.
            // Value-stride references already point to a complete register-sized slot.
            if list_val.is_fat_ref() {
                let fr = list_val.as_fat_ref();
                let len = fr.len() as i64;
                if index < 0 || index >= len {
                    return Err(InterpreterError::IndexOutOfBounds {
                        index,
                        length: len as usize,
                    });
                }
                if fr.reserved != 0 {
                    let reference = state.heap.project_packed_slice_element(fr, index as usize, receiver.capabilities)?;
                    state.set_reg(dst, reference);
                    return Ok(DispatchResult::Continue);
                }
                let elem_ptr = unsafe {
                    fr.ptr().add((index as usize) * std::mem::size_of::<Value>())
                };
                let reference = crate::value::ThinRef::new(
                    elem_ptr, fr.generation(), fr.epoch(), receiver.capabilities,
                );
                state.set_reg(dst, Value::from_thin_ref(reference));
                return Ok(DispatchResult::Continue);
            }

            if list_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            if !list_val.is_regular_ptr() {
                return Err(InterpreterError::TypeMismatch {
                    expected: "list or array pointer",
                    got: "non-pointer",
                    operation: "RefListElement",
                });
            }
            let ptr = list_val.as_ptr::<u8>();
            if ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }

            // Layout: base → ObjectHeader → [len:Value, cap:Value, backing_ptr:Value].
            // The first element is at `backing_ptr + OBJECT_HEADER_SIZE`.
            // Alignment-checked header read: a misaligned pointer
            // cannot be a valid header, so it cannot describe a LIST
            // or inline array.  Return a typed error instead of
            // aborting the interpreter through the Rust runtime's UB
            // alignment check.
            let header = match unsafe { heap::ObjectHeader::try_from_ptr(ptr) } {
                Some(h) => h,
                None => return Err(InterpreterError::NullPointer),
            };

            // **T1449 RLE-KNOWS-THE-PACK-1** — a stamped BYTE_SLICE is neither
            // a LIST nor an inline array, and this arm listed only those two.
            //
            // The `else` leg below computes `header.size / size_of::<Value>()`
            // and walks elements straight after the header — true of an inline
            // array, false of a pack, whose bytes live BEHIND a data pointer at
            // +24 and are one byte apiece. For `"abc".as_bytes()` that arithmetic
            // answered 2, so `&self.slice[2]` inside `SliceIter.next` refused
            // with "index 2 for list of length 2" — while `bs.len()` said 3 and
            // an INDEXED walk over all three elements summed correctly.
            //
            // Measured 2026-09-12, three readings of one pack at Tier 0:
            //
            //     bs.len()                3   correct
            //     indexed sum over 3      294 correct
            //     for b in bs.iter()      refused at index 2
            //
            // `byte_slice_payload` is the tree's own answer — "the single
            // inspection API all typed BYTE_SLICE consumer arms use — no site
            // re-implements the header probe" — and this site was
            // re-implementing it by omission.
            if header.type_id == TypeId::BYTE_SLICE {
                let (_, len) = unsafe { heap::byte_slice_payload(ptr) };
                let len = len as i64;
                if index < 0 || index >= len {
                    return Err(InterpreterError::IndexOutOfBounds {
                        index,
                        length: len as usize,
                    });
                }
                // IN BOUNDS AND STILL NOT REPRESENTABLE, which is the honest
                // answer and not a stopgap: a pack's elements are ONE BYTE
                // apiece, and every consumer of what this arm returns — the
                // generic `Deref`, the dispatch paths, `GetVariantData` —
                // reads a whole `Value` from the address. Handing back a raw
                // byte pointer makes them read seven neighbouring bytes as
                // part of the number.
                //
                // MEASURED, by doing exactly that first: the refusal below
                // replaced a silent `9223372036854775807`, a denormal float
                // and a zero, from three programmes that had been refused
                // outright a moment earlier.
                //
                // This is the same position the FatRef arm above already
                // takes for a raw-stride slice, in the same words. The
                // difference is only that a stamped pack never reached it:
                // it fell through to the inline-array leg, whose
                // `header.size / size_of::<Value>()` answered 2 for a
                // three-byte pack, so the refusal that DID come out named the
                // wrong reason ("index 2 for list of length 2") while
                // `bs.len()` said 3.
                //
                // Representing this properly needs the element STRIDE to
                // travel with the reference — T1450's campaign — not another
                // arm here.
                return Err(InterpreterError::Panic {
                    message: format!(
                        "interior reference into a packed byte slice (index {index} of {len}) \
                         is not representable — a pack's elements are one byte and every \
                         consumer of an interior reference reads a whole Value from it. \
                         Index the slice by value instead (T1449 / FATREF-INTERIOR-REF-1)"
                    ),
                });
            }

            let elem_ptr = if header.type_id == TypeId::LIST {
                let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                let len = unsafe { (*data_ptr).as_i64() } as usize;
                if index < 0 || (index as usize) >= len {
                    return Err(InterpreterError::IndexOutOfBounds { index, length: len });
                }
                let backing = state.heap.backing_view(
                    value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8,
                );
                let offset = (index as usize) * std::mem::size_of::<Value>();
                unsafe { backing.data.add(offset) }
            } else {
                // Inline array / tuple: elements live directly after the
                // header.
                let element_count = header.size as usize / std::mem::size_of::<Value>();
                if index < 0 || (index as usize) >= element_count {
                    return Err(InterpreterError::IndexOutOfBounds {
                        index,
                        length: element_count,
                    });
                }
                let offset =
                    heap::OBJECT_HEADER_SIZE + (index as usize) * std::mem::size_of::<Value>();
                unsafe { ptr.add(offset) }
            };

            // Inline Value slots share their allocation's lifetime.
            let reference = if state.heap.contains(ptr.cast()) && !header.type_id.is_list_like() {
                let offset = index as usize * std::mem::size_of::<Value>();
                state.heap.project_object_field(ptr as usize, offset, receiver.capabilities)?
            } else if let Some((base, extent)) = bridge_projection_extent(state, elem_ptr as usize)? {
                state.heap.project_raw_slot(base, extent, elem_ptr as usize - base, receiver.capabilities)?
            } else {
                return Err(InterpreterError::InvalidOperand {
                    message: "indexed reference has no live storage owner".into(),
                });
            };
            state.set_reg(dst, reference);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefRawAddr) => {
            // Interior reference from a raw ADDRESS in an int register
            // (`&*self.ptr.offset(i)` — see the opcode doc). Mirrors the
            // RefListElement tail: register the address as a heap-interior
            // pointer so the generic Deref / dispatch / GetVariantData
            // paths read the pointee Value, then hand out a ptr Value.
            // Format: dst:reg, addr:reg
            let dst = read_reg(state)?;
            let addr_reg = read_reg(state)?;
            let addr_val = state.get_reg(addr_reg);
            if addr_val.is_projected_slot() {
                return Err(InterpreterError::InvalidOperand {
                    message: "managed slot cannot be exported as a raw address".into(),
                });
            }
            let addr: usize = if addr_val.is_int() {
                addr_val.as_i64() as usize
            } else if addr_val.is_ptr() && !addr_val.is_nil() {
                addr_val.as_ptr::<u8>() as usize
            } else {
                0
            };
            if addr == 0 {
                state.set_reg(dst, Value::nil());
            } else {
                state.cbgr_mutable_ptrs.insert(addr);
                if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
                    eprintln!("[raw-addr] insert {:#x}", addr);
                }
                state.set_reg(dst, Value::from_ptr(addr as *mut u8));
            }
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefField) => {
            // A managed field borrows its object's storage, independent of the
            // producing call frame. The owner's revocable ticket also prevents
            // a freed/recycled address from reviving the reference.
            //
            // Format: dst:reg, base:reg, field_idx:varint
            let ([dst, base_reg], field_idx) =
                super::bytecode_io::read_operand(state, crate::encoding::decode_record_field_projection)?;
            let field_idx = field_idx as usize;

            let receiver = super::cbgr_helpers::resolve_receiver_place(
                state, state.get_reg(base_reg),
            )?.into_record(state)?;
            let capabilities = receiver.field_capabilities();
            let base_val = receiver.value;

            let field_offset = field_idx.checked_mul(std::mem::size_of::<Value>())
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "RefField: field offset overflow".into(),
                })?;
            if let Some(slot) = super::cbgr_helpers::raw_record_field_slot(state, base_val, field_offset)? {
                let address = slot as usize;
                let (owner, len) = bridge_projection_extent(state, address)?
                    .ok_or_else(|| InterpreterError::InvalidOperand {
                        message: "RefField: missing backing allocation for raw field".into(),
                    })?;
                let reference = state.heap.project_raw_slot(
                    owner, len, address - owner, capabilities,
                )?;
                state.set_reg(dst, reference);
                return Ok(DispatchResult::Continue);
            }

            if !base_val.is_ptr() || base_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            let mut ptr = base_val.as_ptr::<u8>();
            if ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }

            // Mirror the GetF auto-deref chain for receivers that wrap
            // the actual record (Heap<T>, mutable interior ptr,
            // Shared<T> refcount slot, variant payload).  Without this
            // mirror, `&self.field` taken on a `Heap<T>` or `Shared<T>`
            // carrier would compute an offset into the wrapper instead
            // of the inner record.

            // CBGR Heap<T> allocation: data area is preceded by a
            // 32-byte AllocationHeader; payload[0] is a pointer to the
            // inner record.
            {
                let header_addr = (ptr as usize).wrapping_sub(32);
                if state.cbgr_allocations.contains(&header_addr) {
                    let inner = unsafe { *(ptr as *const Value) };
                    if inner.is_ptr() && !inner.is_nil() {
                        ptr = inner.as_ptr::<u8>();
                        if ptr.is_null() {
                            return Err(InterpreterError::NullPointer);
                        }
                    }
                }
            }

            // Interior-pointer auto-deref (mirror of GetF lines 217-230):
            // when the base is itself a tracked mutable interior pointer
            // (produced by an earlier RefField/RefListElement), the slot
            // it addresses holds a `Value`.  Load that Value and, if it
            // points to a heap object, follow the pointer so the field
            // resolves on the addressed record rather than on the wrapper.
            if state.cbgr_mutable_ptrs.contains(&(ptr as usize))
                && (ptr as usize).is_multiple_of(std::mem::align_of::<Value>())
            {
                let inner = unsafe { *(ptr as *const Value) };
                if inner.is_ptr() && !inner.is_nil() {
                    ptr = inner.as_ptr::<u8>();
                    if ptr.is_null() {
                        return Err(InterpreterError::NullPointer);
                    }
                }
            }

            if !state.heap.contains(ptr.cast::<heap::ObjectHeader>()) {
                return Err(InterpreterError::InvalidOperand {
                    message: "field reference receiver has no live object or raw allocation".into(),
                });
            }

            // Object-header alignment + Shared<T> / variant unwrap.
            if !(ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
                return Err(InterpreterError::Panic {
                    message: format!(
                        "misaligned pointer {:p} for RefField (requires {}-byte alignment)",
                        ptr,
                        std::mem::align_of::<heap::ObjectHeader>()
                    ),
                });
            }
            // SAFETY: alignment + non-null verified above; every VBC
            // heap object starts with an ObjectHeader.
            let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };

            if header.type_id == TypeId::SHARED {
                // Skip refcount slot to reach the inner Value.
                let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                let inner = unsafe { *data_ptr.add(1) };
                if inner.is_ptr() && !inner.is_nil() {
                    ptr = inner.as_ptr::<u8>();
                    if ptr.is_null() {
                        return Err(InterpreterError::NullPointer);
                    }
                }
            }

            // SAFETY: receiver resolves to a live object. The helper guards
            // alignment, which is also checked on the final pointer below.
            ptr = unsafe { super::cbgr_helpers::variant_record_inner(ptr) }?;

            // Final alignment + bounds check on the unwrapped record.
            if !(ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
                return Err(InterpreterError::Panic {
                    message: format!(
                        "misaligned final pointer {:p} in RefField after auto-deref chain",
                        ptr,
                    ),
                });
            }
            // SAFETY: alignment + non-null verified; object has a
            // header.
            let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };

            let field_end = field_offset
                .checked_add(std::mem::size_of::<Value>())
                .ok_or_else(|| InterpreterError::Panic {
                    message: "RefField: field end offset overflow".into(),
                })?;
            if field_end > header.size as usize {
                return Err(InterpreterError::Panic {
                    message: format!(
                        "RefField: field {} (offset {}+{}={}) exceeds object data size {}",
                        field_idx,
                        field_offset,
                        std::mem::size_of::<Value>(),
                        field_end,
                        header.size
                    ),
                });
            }
            let reference = state.heap.project_object_field(
                ptr as usize, field_offset, capabilities,
            )?;
            state.set_reg(dst, reference);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefFieldNamed) => {
            // #42: interior reference to a field resolved BY NAME at
            // runtime — the `&obj.field` twin of GetFieldNamed /
            // SetFieldNamed for receivers the codegen could not type
            // (a positional RefField on a GUESSED index is an interior
            // pointer into the WRONG field). Same resolver authorities
            // as the by-name read/write doors (resolve_arg_value +
            // field_named_object + field_named_index) so the three
            // by-name doors can never drift; the same revocable object-field
            // product as RefField retains its exact allocation lifetime.
            // Format: dst:reg, base:reg, name:varint(StringId).
            let ([dst, base_reg], name_sid) =
                super::bytecode_io::read_operand(state, crate::encoding::decode_record_field_projection)?;

            let receiver = super::cbgr_helpers::resolve_receiver_place(
                state, state.get_reg(base_reg),
            )?.into_record(state)?;
            let capabilities = receiver.field_capabilities();
            let base_val = receiver.value;
            let (tid, base_ptr) =
                super::extended::field_named_object(state, base_val, "RefFieldNamed")?;
            let field_idx =
                super::extended::field_named_index(&state.module, tid, name_sid, "RefFieldNamed")?;

            // SAFETY: field_named_object verified a live header; the
            // descriptor-resolved index is in-bounds for the declared
            // layout, and the size gate below re-checks the concrete
            // allocation.
            let header = unsafe { heap::ObjectHeader::ref_or_stub(base_ptr) };
            let field_offset = field_idx * std::mem::size_of::<Value>();
            if field_offset + std::mem::size_of::<Value>() > header.size as usize {
                return Err(InterpreterError::Panic {
                    message: format!(
                        "RefFieldNamed: field {} (offset {}) exceeds object data size {}",
                        field_idx, field_offset, header.size
                    ),
                });
            }
            let reference = state.heap.project_object_field(
                base_ptr as usize, field_offset, capabilities,
            )?;
            state.set_reg(dst, reference);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefSliceRaw) => {
            let view = super::bytecode_io::read_operand(state, crate::encoding::RawSliceOperands::decode)?;
            let ptr_val = state.get_reg(view.ptr);
            let len = state.get_reg(view.len).try_as_i64().ok_or_else(|| {
                InterpreterError::InvalidOperand {
                    message: "raw slice length must be an integer".into(),
                }
            })? as u64;
            let elem = view.stride();

            let raw_ptr = if ptr_val.is_thin_ref() {
                ptr_val.raw_thin_ref()?.ptr
            } else if ptr_val.is_regular_ptr() {
                ptr_val.as_ptr::<u8>()
            } else if ptr_val.is_fat_ref() {
                ptr_val.as_fat_ref().ptr()
            } else if ptr_val.is_int() {
                // Raw integer-encoded pointer (rare but possible via as casts).
                ptr_val.as_i64() as *mut u8
            } else {
                std::ptr::null_mut()
            };

            let mut fat_ref = FatRef::slice(
                raw_ptr,
                0,
                state.heap.current_epoch(),
                Capabilities::MUT_EXCLUSIVE,
                len,
            );
            // reserved carries the stride (0 = NaN-boxed Value slots —
            // the 8-byte case IS the Value-array case for raw parts).
            fat_ref.reserved = if elem == 8 { 0 } else { elem as u32 };

            state.set_reg(view.dst, Value::from_fat_ref(fat_ref));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefSlice) => {
            let ([dst, src_reg, start_reg, len_reg], layout) =
                super::bytecode_io::read_operand(state, crate::encoding::SliceProjectionLayout::decode)?;
            let mut receiver = super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(src_reg))?;
            receiver.capabilities = layout.access.restrict(receiver.capabilities);
            let start_value = state.get_reg(start_reg).try_as_i64().ok_or_else(|| {
                InterpreterError::InvalidOperand {
                    message: "slice start is not Int".into(),
                }
            })?;
            let len_value = state.get_reg(len_reg).try_as_i64().ok_or_else(|| {
                InterpreterError::InvalidOperand {
                    message: "slice length is not Int".into(),
                }
            })?;
            let start =
                usize::try_from(start_value).map_err(|_| InterpreterError::InvalidOperand {
                    message: "slice start is negative".into(),
                })?;
            let len = usize::try_from(len_value).map_err(|_| InterpreterError::InvalidOperand {
                message: "slice length is negative".into(),
            })?;
            if let Some(view) = super::list_storage::project_view(state, &receiver, start, Some(len))?
            {
                state.set_reg(dst, view);
                return Ok(DispatchResult::Continue);
            }
            let src = receiver.value;
            let len = len as u64;

            // Canonical container/FatRef path (mirrors SliceSubslice below).
            // The shared descriptor keeps List/ByteList strides and lengths
            // aligned with as_slice, without an intermediate allocation.
            // A FatRef src —
            // a slice-of-a-slice, e.g. `&remaining[..n]` where `remaining`
            // is itself a byte-slice from `text.as_bytes()` (HttpParser.feed
            // re-slices `&buf[pos..]`) — shares TAG_POINTER, so the generic
            // pointer path below would take its FAT_REF_MARKER payload as a
            // heap address (both for `base_ptr` and the `try_type_id`
            // elem-size probe) → SIGSEGV. Re-slice directly, carrying the
            // element stride in `reserved` (1/2/4/8 for raw integers, 0 =
            // NaN-boxed Value) so we don't walk past the end of a byte slice.
            if let Some(fat_ref) = container_slice_descriptor(state, src) {
                let view = fat_subslice(fat_ref, start, len, receiver.capabilities)?;
                state.set_reg(dst, Value::from_fat_ref(view));
                return Ok(DispatchResult::Continue);
            }

            // BYTE_SLICE fast-path (ARCH-P5).  `&buf[pos..]` where `buf`
            // is a `text.as_bytes()` byte view (the HttpParser.feed
            // re-slice pattern) — produce a NEW BYTE_SLICE object
            // `{ptr + start, len}` (stride 1).  Without this arm, the
            // generic pointer path below would probe the 528 header,
            // skip it, and treat the raw `{ptr, len}` payload words as
            // element data.
            if let Some((base, src_len)) = heap::value_as_byte_slice(&src) {
                validate_slice_range(start, len, src_len)?;
                // SAFETY: the range was validated against this view's length.
                let new_ptr = if start == 0 {
                    base
                } else {
                    unsafe { base.add(start) }
                };
                let mut view = FatRef::slice(new_ptr, 0, state.heap.current_epoch(),
                    receiver.capabilities.intersect(&Capabilities::MUT_EXCLUSIVE), len);
                view.reserved = 1;
                state.set_reg(dst, Value::from_fat_ref(view));
                return Ok(DispatchResult::Continue);
            }

            // Get the base pointer from source - could be a pointer, thin ref, or object.
            // `is_regular_ptr` (NOT `is_ptr`) leads: a FatRef/ThinRef shares
            // TAG_POINTER but sets SPECIAL_VALUE_MARKER, so `is_ptr()` is
            // true for it and the first arm's `as_ptr::<u8>()` would return
            // the FAT_REF_MARKER payload — which `try_from_ptr` below then
            // dereferences → SIGSEGV. Trigger: `&slice[range]` where `slice`
            // is itself a FatRef (slice-of-a-slice, e.g. HttpParser.feed's
            // `&remaining[..scan_end]` over `&buf[pos..]`). Gating on
            // is_regular_ptr routes a FatRef to the is_fat_ref arm below.
            let mut base_ptr = if src.is_regular_ptr() {
                // eprintln!("[DEBUG RefSlice] src is pointer: {:p}", src.as_ptr::<u8>());
                src.as_ptr::<u8>()
            } else if src.is_thin_ref() {
                let tr = src.raw_thin_ref()?;
                // eprintln!("[DEBUG RefSlice] src is thin_ref: {:p}", tr.ptr);
                tr.ptr
            } else if src.is_fat_ref() {
                let fr = src.as_fat_ref();
                // eprintln!("[DEBUG RefSlice] src is fat_ref: {:p}", fr.ptr());
                fr.ptr()
            } else {
                // eprintln!("[DEBUG RefSlice] src is none of the above, using null");
                // Fallback: treat as null for non-pointer values
                std::ptr::null_mut()
            };

            // If base_ptr is a List object, follow backing_ptr to get actual data.
            // Alignment-checked: a misaligned base_ptr can't be a
            // header, so the LIST / typed-array discrimination
            // collapses to "treat as opaque bytes" — caller's
            // downstream offsetting still works since `base_ptr.add(start * elem_size)`
            // is alignment-agnostic for bytewise reads.
            if let Some(header) = unsafe { heap::ObjectHeader::try_from_ptr(base_ptr) } {
                if header.type_id == TypeId::LIST {
                    // List layout: [ObjectHeader][len: Value][cap: Value][backing_ptr: Value]
                    // backing_ptr points to another array object with the actual elements
                    let backing_ptr_val =
                        unsafe { *(base_ptr.add(heap::LIST_PTR_OFFSET) as *const Value) };
                    let backing = state.heap.backing_view(value_as_addr(backing_ptr_val) as *mut u8);
                    if !backing.data.is_null() {
                        base_ptr = backing.data;
                    }
                } else {
                    // Known packed arrays use the descriptor arm above. The
                    // remaining inline arrays store NaN-boxed Value slots.
                    // Layout: [ObjectHeader][data...] — skip past the header.
                    validate_slice_range(
                        start,
                        len,
                        header.size as u64 / std::mem::size_of::<Value>() as u64,
                    )?;
                    base_ptr = unsafe { base_ptr.add(heap::OBJECT_HEADER_SIZE) };
                }
            }

            // Determine element size based on source TypeId
            // For typed arrays (U8, U16, U32, U64), elements are stored as raw integers
            // For LIST and other types, elements are NaN-boxed Values (elem_size = 0 signals Value)
            let elem_size: u32 = if !src.is_regular_ptr() {
                // FatRef handled by the fast-path above; a ThinRef / non-ptr
                // has no heap header to probe → NaN-boxed Values. (`is_ptr`
                // would be true for a ThinRef and read its marker as a ptr.)
                0 // Default to Value
            } else {
                let src_ptr = src.as_ptr::<u8>();
                // Alignment-checked header read: misaligned src means
                // "treat as NaN-boxed Values" (the default), since
                // there's no valid type_id to consult.
                match unsafe { heap::ObjectHeader::try_type_id(src_ptr) } {
                    Some(TypeId::U8) => 1,
                    Some(TypeId::U16) => 2,
                    Some(TypeId::U32) => 4,
                    Some(TypeId::U64) => 8,
                    _ => 0, // LIST, UNIT, misaligned, or null → NaN-boxed Values
                }
            };
            // eprintln!("[DEBUG RefSlice] elem_size={}", elem_size);

            // Adjust pointer by start offset based on element size
            let actual_elem_size = if elem_size == 0 {
                std::mem::size_of::<Value>()
            } else {
                elem_size as usize
            };
            let slice_ptr = if !base_ptr.is_null() {
                unsafe { base_ptr.add(start * actual_elem_size) }
            } else {
                base_ptr
            };

            // Create FatRef with slice pointer and length as metadata
            // Use generation=0 and current epoch for interpreter simplicity
            // Store elem_size in reserved field: 0 = Value, 1/2/4/8 = raw integer size
            let mut fat_ref = FatRef::slice(
                slice_ptr,
                0, // generation (not tracked in interpreter)
                state.heap.current_epoch(),
                receiver.capabilities.intersect(&Capabilities::MUT_EXCLUSIVE),
                len,
            );
            fat_ref.reserved = elem_size;

            state.set_reg(dst, Value::from_fat_ref(fat_ref));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefInterior) => {
            // Create interior reference to struct field
            // Format: dst:reg, base:reg, field_offset:u32
            let dst = read_reg(state)?;
            let base_reg = read_reg(state)?;
            let field_offset = read_u32(state)?;

            let base = state.get_reg(base_reg);
            if base.is_regular_ptr() {
                let base_ptr = base.as_ptr::<u8>();
                let field_ptr = unsafe { base_ptr.add(field_offset as usize) };
                state.set_reg(dst, Value::from_ptr(field_ptr));
            } else if base.is_nil() {
                state.set_reg(dst, Value::nil());
            } else {
                return Err(InterpreterError::TypeMismatch {
                    expected: "pointer",
                    got: "non-pointer",
                    operation: "RefInterior",
                });
            }
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefArrayElement) => {
            // Create interior reference to array element
            // Format: dst:reg, base:reg, index:reg
            let dst = read_reg(state)?;
            let base_reg = read_reg(state)?;
            let index_reg = read_reg(state)?;

            let base = state.get_reg(base_reg);
            let index_i64 = state
                .get_reg(index_reg)
                .try_as_i64()
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "RefArrayElement index must be an Int".into(),
                })?;
            if index_i64 < 0 {
                return Err(InterpreterError::IndexOutOfBounds {
                    index: index_i64,
                    length: 0,
                });
            }
            let index = index_i64 as usize;

            if base.is_regular_ptr() {
                let base_ptr = base.as_ptr::<u8>();
                let byte_offset = index
                    .checked_mul(std::mem::size_of::<Value>())
                    .ok_or(InterpreterError::IntegerOverflow {
                        operation: "RefArrayElement",
                    })?;
                // Assume Value-sized elements (8 bytes)
                let elem_ptr = unsafe { base_ptr.add(byte_offset) };
                state.set_reg(dst, Value::from_ptr(elem_ptr));
            } else if base.is_nil() {
                state.set_reg(dst, Value::nil());
            } else {
                return Err(InterpreterError::TypeMismatch {
                    expected: "array pointer",
                    got: "non-pointer",
                    operation: "RefArrayElement",
                });
            }
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefTrait) => {
            // Create reference to trait object (fat pointer with vtable)
            // Format: dst:reg, src:reg, vtable_id:u32
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let _vtable_id = read_u32(state)?;

            // Simplified: just pass through the reference
            let src = state.get_reg(src_reg);
            state.set_reg(dst, src);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::Unslice) => {
            // Get underlying pointer from slice reference
            // Format: dst:reg, slice_ref:reg
            let dst = read_reg(state)?;
            let slice_reg = read_reg(state)?;

            let slice = state.get_reg(slice_reg);
            // Extract pointer from the FatRef (slice)
            let ptr_value = if slice.is_fat_ref() {
                // For FatRef (slice), extract the pointer from the thin ref portion
                let fat_ref = slice.as_fat_ref();
                state.heap.readable_slice_access(fat_ref)?;
                Value::from_ptr(fat_ref.ptr())
            } else if slice.is_thin_ref() {
                // For ThinRef, extract the pointer directly
                let thin_ref = slice.raw_thin_ref()?;
                Value::from_ptr(thin_ref.ptr)
            } else if slice.is_regular_ptr() {
                let base = slice.as_ptr::<u8>();
                let data = if state.heap.contains(base.cast()) {
                    // SAFETY: exact membership proves this is a live header.
                    // A byte view stores a pointer; packed arrays store their
                    // elements inline immediately after the header.
                    unsafe {
                        match (*base.cast::<heap::ObjectHeader>()).type_id {
                            TypeId::BYTE_SLICE => heap::byte_slice_payload(base).0,
                            tid if heap::typed_array_element_spec(tid).is_some() => {
                                base.add(heap::OBJECT_HEADER_SIZE)
                            }
                            _ => base,
                        }
                    }
                } else {
                    base
                };
                Value::from_ptr(data)
            } else {
                // For non-reference types, return null pointer
                Value::from_ptr(std::ptr::null_mut::<u8>())
            };
            state.set_reg(dst, ptr_value);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::SliceLen) => {
            // Get slice length from FatRef
            // Format: dst:reg, slice_ref:reg
            let dst = read_reg(state)?;
            let slice_reg = read_reg(state)?;

            let len = slice_length(state, state.get_reg(slice_reg))?.unwrap_or(0);
            state.set_reg(dst, Value::from_i64(len));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::SliceGet) => {
            // Get element at index from slice (bounds-checked)
            // Format: dst:reg, slice_ref:reg, index:reg
            let dst = read_reg(state)?;
            let slice_reg = read_reg(state)?;
            let index_reg = read_reg(state)?;

            let place =
                super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(slice_reg))?;
            let slice = place.value;
            let index = state.get_reg(index_reg).as_i64() as usize;
            if state.heap.projection_len(slice)?.is_some() {
                let value = state.heap.read_projected_index(slice, index)?;
                state.set_reg(dst, value);
                return Ok(DispatchResult::Continue);
            }

            // Respect fat_ref.reserved as the element stride: 1/2/4/8 for
            // raw integer arrays (bytes included) and 0 for NaN-boxed
            // Value arrays. A fixed `*const Value` read truncates byte
            // slices to the first element's tag bits.
            let value = if slice.is_fat_ref() {
                let fat_ref = slice.as_fat_ref();
                let len = fat_ref.len() as usize;
                if index < len {
                    super::memory_collections::check_raw_fat_view(state, &fat_ref, "SliceGet")?;
                    let base = fat_ref.ptr();
                    match fat_ref.reserved {
                        0 => unsafe { *(base as *const Value).add(index) },
                        1 => Value::from_i64(unsafe { *base.add(index) } as i64),
                        2 => Value::from_i64(unsafe {
                            std::ptr::read_unaligned(base.add(index * 2) as *const i16)
                        } as i64),
                        4 => Value::from_i64(unsafe {
                            std::ptr::read_unaligned(base.add(index * 4) as *const i32)
                        } as i64),
                        8 => Value::from_i64(unsafe {
                            std::ptr::read_unaligned(base.add(index * 8) as *const i64)
                        }),
                        0x84 | 0x88 => super::memory_collections::fat_ref_read_element(&fat_ref, index),
                        _ => unsafe { *(base as *const Value).add(index) },
                    }
                } else {
                    return Err(crate::interpreter::InterpreterError::IndexOutOfBounds {
                        index: index as i64,
                        length: len,
                    });
                }
            } else if let Some((base, len)) = heap::value_as_byte_slice(&slice) {
                // BYTE_SLICE byte view (ARCH-P5): bounds-checked raw
                // byte read, zero-extended into the Int NaN-box.
                if (index as u64) < len {
                    super::memory_collections::check_raw_index_view(state, base, len, 1, "SliceGet")?;
                    Value::from_i64(unsafe { *base.add(index) } as i64)
                } else {
                    return Err(crate::interpreter::InterpreterError::IndexOutOfBounds {
                        index: index as i64,
                        length: len as usize,
                    });
                }
            } else {
                Value::nil()
            };
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::SliceGetUnchecked) => {
            // Get element at index from slice (unchecked). Same stride
            // dispatch as SliceGet, without the bounds check.
            let dst = read_reg(state)?;
            let slice_reg = read_reg(state)?;
            let index_reg = read_reg(state)?;

            let place =
                super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(slice_reg))?;
            let slice = place.value;
            let index = state.get_reg(index_reg).as_i64() as usize;
            if state.heap.projection_len(slice)?.is_some() {
                let value = state.heap.read_projected_index(slice, index)?;
                state.set_reg(dst, value);
                return Ok(DispatchResult::Continue);
            }

            let value = if slice.is_fat_ref() {
                let fat_ref = slice.as_fat_ref();
                super::memory_collections::check_raw_fat_view(state, &fat_ref, "SliceGetUnchecked")?;
                let base = fat_ref.ptr();
                match fat_ref.reserved {
                    0 => unsafe { *(base as *const Value).add(index) },
                    1 => Value::from_i64(unsafe { *base.add(index) } as i64),
                    2 => Value::from_i64(unsafe {
                        std::ptr::read_unaligned(base.add(index * 2) as *const i16)
                    } as i64),
                    4 => Value::from_i64(unsafe {
                        std::ptr::read_unaligned(base.add(index * 4) as *const i32)
                    } as i64),
                    8 => Value::from_i64(unsafe {
                        std::ptr::read_unaligned(base.add(index * 8) as *const i64)
                    }),
                    0x84 | 0x88 => super::memory_collections::fat_ref_read_element(&fat_ref, index),
                    _ => unsafe { *(base as *const Value).add(index) },
                }
            } else if let Some((base, len)) = heap::value_as_byte_slice(&slice) {
                // BYTE_SLICE byte view (ARCH-P5): unchecked raw byte read.
                super::memory_collections::check_raw_index_view(state, base, len, 1, "SliceGetUnchecked")?;
                Value::from_i64(unsafe { *base.add(index) } as i64)
            } else {
                Value::nil()
            };
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::SliceSubslice) => {
            // Create subslice from existing slice
            // Format: dst:reg, src:reg, start:reg, end:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let start_reg = read_reg(state)?;
            let end_reg = read_reg(state)?;

            // SLICE-SUBSLICE-RESOLVE-1 (#51 runtime leg): the receiver
            // arrives as a register-encoded CBGR ref / ThinRef when the
            // callee param is `slice: &[T]` — resolve to the referent
            // FatRef BEFORE classifying (GetE/IterInit precedent).
            // Pre-fix the unresolved ref fell through the FatRef and
            // byte-slice arms into a SILENT `src` passthrough:
            // `s.slice(1,5)` returned the WHOLE slice.
            let place = super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(src_reg))?;
            let src = place.value;
            let start = state.get_reg(start_reg).as_i64() as u64;
            let end = state.get_reg(end_reg).as_i64() as u64;
            if state.heap.projection_len(src)?.is_some() {
                let count =
                    end.checked_sub(start)
                        .ok_or_else(|| InterpreterError::InvalidOperand {
                            message: "slice end precedes its start".into(),
                        })?;
                let view = state.heap.project_subsequence(
                    src,
                    start as usize,
                    count as usize,
                    place.capabilities,
                )?;
                state.set_reg(dst, view);
                return Ok(DispatchResult::Continue);
            }

            // Create new FatRef with adjusted pointer and length. The
            // element stride comes from fat_ref.reserved (1/2/4/8 for raw
            // integers, 0 = NaN-boxed Value) — using a fixed
            // `sizeof(Value)` here would walk past the end of byte slices
            // (text.as_bytes(), binary buffers).
            let result = if src.is_fat_ref() {
                let fat_ref = src.as_fat_ref();
                let len = fat_ref.len();
                if start <= end && end <= len {
                    let view = fat_subslice(fat_ref, start as usize, end - start, place.capabilities)?;
                    Value::from_fat_ref(view)
                } else {
                    return Err(crate::interpreter::InterpreterError::IndexOutOfBounds {
                        index: end as i64,
                        length: len as usize,
                    });
                }
            } else if let Some((base, len)) = heap::value_as_byte_slice(&src) {
                // BYTE_SLICE byte view (ARCH-P5): bounds-checked
                // re-slice producing a NEW BYTE_SLICE object
                // `{ptr + start, end - start}` (stride 1) — covers
                // subslice-of-subslice chains.
                if start <= end && end <= len {
                    // SAFETY: `start <= len` verified above; the source
                    // view addresses `len` bytes at `base`.
                    let new_ptr = unsafe { base.add(start as usize) };
                    let obj = state.heap.alloc_byte_slice(new_ptr, end - start)?;
                    state.record_allocation();
                    Value::from_ptr(obj.as_ptr() as *mut u8)
                } else {
                    return Err(crate::interpreter::InterpreterError::IndexOutOfBounds {
                        index: end as i64,
                        length: len as usize,
                    });
                }
            } else {
                // Never a guessed slot / silent identity — a receiver
                // that is neither a FatRef nor a byte-slice view means
                // the ref-resolution contract above was violated.
                return Err(crate::interpreter::InterpreterError::Panic {
                    message: format!(
                        "slice_subslice: receiver is neither FatRef nor byte-slice \
                         (bits {:#x}) — SLICE-SUBSLICE-RESOLVE-1",
                        src.to_bits()
                    ),
                });
            };
            state.set_reg(dst, result);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::SliceSplitAt) => {
            // Split slice at index into two slices
            // Format: dst1:reg, dst2:reg, src:reg, mid:reg
            let dst1 = read_reg(state)?;
            let dst2 = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let mid_reg = read_reg(state)?;

            // SLICE-SUBSLICE-RESOLVE-1: same ref-resolution contract as
            // SliceSubslice above.
            let place = super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(src_reg))?;
            let src = place.value;
            let mid = state.get_reg(mid_reg).as_i64() as u64;
            if let Some(len) = state.heap.projection_len(src)? {
                if mid > len as u64 {
                    return Err(InterpreterError::IndexOutOfBounds {
                        index: mid as i64,
                        length: len,
                    });
                }
                let left =
                    state
                        .heap
                        .project_subsequence(src, 0, mid as usize, place.capabilities)?;
                let right = state.heap.project_subsequence(
                    src,
                    mid as usize,
                    len - mid as usize,
                    place.capabilities,
                )?;
                state.set_reg(dst1, left);
                state.set_reg(dst2, right);
                return Ok(DispatchResult::Continue);
            }

            if src.is_fat_ref() {
                let fat_ref = src.as_fat_ref();
                let len = fat_ref.len();
                if mid <= len {
                    let left_ref = fat_subslice(fat_ref, 0, mid, place.capabilities)?;
                    let right_ref = fat_subslice(fat_ref, mid as usize, len - mid, place.capabilities)?;
                    state.set_reg(dst1, Value::from_fat_ref(left_ref));
                    state.set_reg(dst2, Value::from_fat_ref(right_ref));
                } else {
                    return Err(crate::interpreter::InterpreterError::IndexOutOfBounds {
                        index: mid as i64,
                        length: len as usize,
                    });
                }
            } else if let Some((base, len)) = heap::value_as_byte_slice(&src) {
                // BYTE_SLICE byte view (ARCH-P5): split into TWO new
                // BYTE_SLICE objects `{ptr, mid}` / `{ptr + mid,
                // len - mid}` (stride 1).
                if mid <= len {
                    let left = state.heap.alloc_byte_slice(base, mid)?;
                    state.record_allocation();
                    // SAFETY: `mid <= len` verified above; the source
                    // view addresses `len` bytes at `base`.
                    let right_ptr = unsafe { base.add(mid as usize) };
                    let right = state.heap.alloc_byte_slice(right_ptr, len - mid)?;
                    state.record_allocation();
                    state.set_reg(dst1, Value::from_ptr(left.as_ptr() as *mut u8));
                    state.set_reg(dst2, Value::from_ptr(right.as_ptr() as *mut u8));
                } else {
                    return Err(crate::interpreter::InterpreterError::IndexOutOfBounds {
                        index: mid as i64,
                        length: len as usize,
                    });
                }
            } else {
                return Err(crate::interpreter::InterpreterError::Panic {
                    message: format!(
                        "slice_split_at: receiver is neither FatRef nor byte-slice \
                         (bits {:#x}) — SLICE-SUBSLICE-RESOLVE-1",
                        src.to_bits()
                    ),
                });
            }
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Capability Operations (0x10-0x1F)
        // ================================================================
        Some(CbgrSubOpcode::CapAttenuate) => {
            // Attenuate capabilities (remove permissions)
            // Format: dst:reg, src:reg, cap_mask:u16
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let cap_mask = read_u16(state)? as u32;

            let src_val = state.get_reg(src_reg);

            if src_val.is_thin_ref() {
                let attenuated = state.heap.attenuate_reference(src_val, cap_mask as u16)?;
                state.set_reg(dst, attenuated);
            } else if src_val.is_fat_ref() {
                let view = src_val.as_fat_ref().attenuate(!(cap_mask as u16));
                state.set_reg(dst, Value::from_fat_ref(view));
            } else if is_cbgr_ref(&src_val) {
                // Register-based CBGR reference: attenuate by stripping mutability if WRITE not in mask
                let can_write = (cap_mask & caps::WRITE) != 0;
                if can_write {
                    state.set_reg(dst, src_val);
                } else {
                    // Strip mutability - downgrade &mut to &
                    let attenuated = strip_cbgr_ref_mutability(src_val);
                    state.set_reg(dst, attenuated);
                }
            } else if src_val.is_regular_ptr() && !src_val.is_nil() {
                // Heap-based reference: attenuate by removing from mutable set if WRITE not in mask
                let ptr_addr = src_val.as_ptr::<u8>() as usize;
                if let Some(view) = state.heap.borrow_exposed_field(ptr_addr, cap_mask as u16)? {
                    state.set_reg(dst, view);
                    return Ok(DispatchResult::Continue);
                }
                let can_write = (cap_mask & caps::WRITE) != 0;
                if !can_write {
                    state.cbgr_mutable_ptrs.remove(&ptr_addr);
                }
                state.set_reg(dst, src_val);
            } else {
                state.set_reg(dst, src_val);
            }
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::CapTransfer) => {
            // Transfer ownership (move semantics)
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);

            // Transfer ownership: copy to dst, invalidate src
            state.set_reg(dst, src);

            if is_cbgr_ref(&src) {
                // For register-based refs, bump the generation to invalidate source
                let (abs_index, _) = decode_cbgr_ref(src);
                state.registers.bump_generation(abs_index);
            } else if src.is_regular_ptr() {
                // For heap-based refs, remove from mutable set
                let ptr_addr = src.as_ptr::<u8>() as usize;
                state.cbgr_mutable_ptrs.remove(&ptr_addr);
            }
            state.set_reg(src_reg, Value::nil());
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::CapCheck) => {
            // Check if reference has specific capability
            // Format: dst:reg, src:reg, cap:u8
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let cap = read_u8(state)? as u32;

            let src_val = state.get_reg(src_reg);

            let has_cap = if is_cbgr_ref(&src_val) {
                let is_mut = is_cbgr_ref_mutable(src_val);
                check_capabilities_for_mutability(cap, is_mut)
            } else if src_val.is_regular_ptr() {
                let ptr_addr = src_val.as_ptr::<u8>() as usize;
                let is_mut = state.cbgr_mutable_ptrs.contains(&ptr_addr);
                check_capabilities_for_mutability(cap, is_mut)
            } else if src_val.is_nil() {
                false
            } else {
                true // Non-reference types have all capabilities
            };

            state.set_reg(dst, Value::from_bool(has_cap));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::CapGet) => {
            // Get current capability mask from reference
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);

            let cap_mask = if is_cbgr_ref(&src_val) {
                let is_mut = is_cbgr_ref_mutable(src_val);
                if is_mut {
                    // Mutable ref: READ | WRITE | MUTABLE | DELEGATE | REVOKE
                    caps::OWNER
                } else {
                    // Immutable ref: READ | BORROWED | DELEGATE
                    caps::READ | caps::BORROWED | caps::DELEGATE
                }
            } else if src_val.is_regular_ptr() {
                let ptr_addr = src_val.as_ptr::<u8>() as usize;
                let is_mut = state.cbgr_mutable_ptrs.contains(&ptr_addr);
                if is_mut {
                    caps::OWNER
                } else {
                    caps::READ | caps::BORROWED | caps::DELEGATE
                }
            } else if src_val.is_nil() {
                0 // Null has no capabilities
            } else {
                caps::ALL // Non-reference types have all capabilities
            };

            state.set_reg(dst, Value::from_i64(cap_mask as i64));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::MakeShared) => {
            // Create shared reference (strip mutability, add BORROWED)
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);

            if is_cbgr_ref(&src) {
                // Strip mutability to create shared reference
                let shared = strip_cbgr_ref_mutability(src);
                state.set_reg(dst, shared);
            } else if src.is_regular_ptr() {
                // Remove from mutable set to create shared reference
                let ptr_addr = src.as_ptr::<u8>() as usize;
                state.cbgr_mutable_ptrs.remove(&ptr_addr);
                state.set_reg(dst, src);
            } else {
                state.set_reg(dst, src);
            }
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::MakeExclusive) => {
            // Create exclusive reference (ensure liveness, grant READ|WRITE|EXCLUSIVE)
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);

            if is_cbgr_ref(&src) {
                // For register-based refs, create mutable version
                let (abs_index, generation) = decode_cbgr_ref(src);
                let exclusive = encode_cbgr_ref_mut(abs_index, generation);
                state.set_reg(dst, exclusive);
            } else if src.is_thin_ref() {
                // Covers both projected object/list field handles and direct ThinRefs.
                let promoted = state.heap.promote_exclusive_reference(src)?;
                state.set_reg(dst, promoted);
            } else if let Some(fat_ref) = src.try_as_fat_ref() {
                state.heap.readable_slice_access(fat_ref)?;
                let promoted = FatRef {
                    thin: crate::value::ThinRef::new(
                        fat_ref.thin.ptr,
                        fat_ref.thin.generation,
                        fat_ref.thin.epoch(),
                        Capabilities::MUT_EXCLUSIVE,
                    ),
                    metadata: fat_ref.metadata,
                    offset: fat_ref.offset,
                    reserved: fat_ref.reserved,
                };
                state.set_reg(dst, Value::from_fat_ref(promoted));
            } else if src.is_regular_ptr() {
                // Add to mutable set to mark as exclusive
                let ptr_addr = src.as_ptr::<u8>() as usize;
                state.cbgr_mutable_ptrs.insert(ptr_addr);
                state.set_reg(dst, src);
            } else {
                state.set_reg(dst, src);
            }
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Generation and Epoch Operations (0x20-0x2F)
        // ================================================================
        Some(CbgrSubOpcode::GetGeneration) => {
            // Get generation counter from reference
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);

            let generation = if is_cbgr_ref(&src_val) {
                // Register-based ref: extract generation from encoded value
                let (_, ref_gen) = decode_cbgr_ref(src_val);
                ref_gen as i64
            } else if src_val.is_thin_ref() {
                state.heap.thin_ref(src_val).map(|tr| tr.generation as i64).unwrap_or(0)
            } else if src_val.is_fat_ref() {
                src_val.as_fat_ref().generation() as i64
            } else if src_val.is_regular_ptr() {
                // T0379: verify allocation membership before reading header memory.
                // Reading `ptr_addr - 32` blindly on a non-CBGR heap object or
                // unowned pointer underflows the allocation.
                let ptr = src_val.as_ptr::<u8>();
                let ptr_addr = ptr as usize;
                let header_addr = ptr_addr
                    .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
                if state.cbgr_allocations.contains(&header_addr) {
                    let gen_ptr = (header_addr
                        + verum_common::layout::ALLOCATION_HEADER_GENERATION_OFFSET as usize)
                        as *const u32;
                    // SAFETY: `header_addr` is a verified live CBGR allocation header.
                    unsafe { *gen_ptr as i64 }
                } else if state.heap.contains(ptr.cast()) {
                    // SAFETY: `ptr` is a verified live heap ObjectHeader.
                    unsafe { (*ptr.cast::<heap::ObjectHeader>()).generation as i64 }
                } else {
                    0
                }
            } else {
                0 // Null or non-reference: no generation
            };

            state.set_reg(dst, Value::from_i64(generation));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::GetEpoch) => {
            // Get epoch from reference
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);

            let epoch = if is_cbgr_ref(&src_val) {
                // Register-based ref: get epoch from register file
                let (abs_index, _) = decode_cbgr_ref(src_val);
                state.registers.get_epoch(abs_index) as i64
            } else if src_val.is_thin_ref() {
                state
                    .heap
                    .thin_ref(src_val)
                    .map(|tr| tr.epoch() as i64)
                    .unwrap_or_else(|_| state.heap.epoch() as i64)
            } else if src_val.is_fat_ref() {
                src_val.as_fat_ref().epoch() as i64
            } else if src_val.is_regular_ptr() {
                // T0379: verify allocation membership before reading header memory.
                let ptr = src_val.as_ptr::<u8>();
                let ptr_addr = ptr as usize;
                let header_addr = ptr_addr
                    .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
                if state.cbgr_allocations.contains(&header_addr) {
                    let epoch_ptr = (header_addr
                        + verum_common::layout::ALLOCATION_HEADER_EPOCH_OFFSET as usize)
                        as *const u16;
                    // SAFETY: `header_addr` is a verified live CBGR allocation header.
                    unsafe { *epoch_ptr as i64 }
                } else if state.heap.contains(ptr.cast()) {
                    // SAFETY: `ptr` is a verified live heap ObjectHeader.
                    unsafe { (*ptr.cast::<heap::ObjectHeader>()).epoch as i64 }
                } else {
                    state.heap.epoch() as i64
                }
            } else {
                state.heap.epoch() as i64 // For non-refs, return current epoch
            };

            state.set_reg(dst, Value::from_i64(epoch));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::ValidateEpoch) => {
            // Validate reference against current epoch using window comparison
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);

            let is_valid = if is_cbgr_ref(&src_val) {
                // Register-based ref: check generation matches and epoch is within window
                let (abs_index, ref_gen) = decode_cbgr_ref(src_val);
                let current_gen = state.registers.get_generation(abs_index);
                let ref_epoch = state.registers.get_epoch(abs_index);
                let global_epoch = state.registers.global_epoch();
                // T0367: register-refs carry a 22-bit generation — compare via
                // the SOLE modulo-2^22 authority (matches the deref validator).
                regref_generation_matches(ref_gen, current_gen)
                    && validate_epoch_window(ref_epoch, global_epoch, EPOCH_WINDOW_SIZE)
            } else if src_val.is_thin_ref() {
                state
                    .heap
                    .thin_ref(src_val)
                    .map(|tr| validate_epoch_window(tr.epoch(), state.heap.epoch(), EPOCH_WINDOW_SIZE))
                    .unwrap_or(false)
            } else if src_val.is_fat_ref() {
                validate_epoch_window(
                    src_val.as_fat_ref().epoch(),
                    state.heap.epoch(),
                    EPOCH_WINDOW_SIZE,
                )
            } else if src_val.is_regular_ptr() {
                // T0379: verify allocation membership before reading header memory.
                let ptr = src_val.as_ptr::<u8>();
                let ptr_addr = ptr as usize;
                let header_addr = ptr_addr
                    .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
                if state.cbgr_allocations.contains(&header_addr) {
                    let epoch_ptr = (header_addr
                        + verum_common::layout::ALLOCATION_HEADER_EPOCH_OFFSET as usize)
                        as *const u16;
                    // SAFETY: `header_addr` is a verified live CBGR allocation header.
                    let ref_epoch = unsafe { *epoch_ptr };
                    validate_epoch_window(ref_epoch, state.heap.epoch(), EPOCH_WINDOW_SIZE)
                } else if state.heap.contains(ptr.cast()) {
                    // SAFETY: `ptr` is a verified live heap ObjectHeader.
                    let ref_epoch = unsafe { (*ptr.cast::<heap::ObjectHeader>()).epoch };
                    validate_epoch_window(ref_epoch, state.heap.epoch(), EPOCH_WINDOW_SIZE)
                } else {
                    false
                }
            } else if src_val.is_nil() {
                false // Null references are always invalid
            } else {
                true // Non-reference types are always valid
            };

            state.set_reg(dst, Value::from_bool(is_valid));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::AdvanceEpoch) => {
            // Advance thread-local epoch
            // Format: (no operands)
            state.heap.advance_epoch();
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::CurrentEpoch) => {
            // Get current thread-local epoch
            // Format: dst:reg
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(state.heap.epoch() as i64));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::PinToEpoch) => {
            // Pin reference to current epoch
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);
            state.set_reg(dst, src);
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Reference Conversion (0x30-0x3F)
        // ================================================================
        Some(CbgrSubOpcode::ThinToFat) => {
            // Convert thin reference to fat reference (with metadata)
            // Format: dst:reg, src:reg, metadata:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let _metadata_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);
            state.set_reg(dst, src);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::FatToThin) => {
            // Convert fat reference to thin reference (discard metadata)
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);
            state.set_reg(dst, src);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::ToRawPtr) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let src = state.get_reg(src_reg);
            let mut raw = src;
            if state.operand_bytecode().is_some_and(|bytes| (state.pc() as usize) < bytes.len()) {
                let storage = read_reg(state)?;
                let id = state.get_reg(storage).try_as_i64()
                    .and_then(|id| u32::try_from(id).ok()).map(TypeId)
                    .ok_or_else(|| InterpreterError::InvalidOperand {
                        message: "invalid native scalar storage declaration".into(),
                    })?;
                if let Some((kind, width)) = crate::module::CType::native_scalar(id)
                    && let Some(index) = super::cbgr_helpers::live_register_slot(state, src)?
                {
                    let address = state.registers.expose_scalar(index, kind, width)
                        .ok_or_else(|| InterpreterError::InvalidOperand {
                            message: "addressed register differs from its declared scalar type".into(),
                        })?;
                    // A shared borrow still names a register, even after its scalar
                    // bytes have been exposed. Keep its slot and permissions so a
                    // load can resolve the cell and a store must check WRITE.
                    // The cell has no bridge allocation header for a ThinRef.
                    if super::cbgr_helpers::is_cbgr_ref_mutable(src) {
                        raw = Value::from_ptr(address);
                    }
                }
            }
            state.set_reg(dst, raw);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::FromRawPtr) => {
            // Create reference from raw pointer (unsafe)
            // Format: dst:reg, ptr:reg, generation:reg, caps:reg
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let _generation_reg = read_reg(state)?;
            let _caps_reg = read_reg(state)?;

            let ptr = state.get_reg(ptr_reg);
            state.set_reg(dst, ptr);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::Reborrow) => {
            // Reborrow reference with same capabilities
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);
            state.set_reg(dst, src);
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Debug and Introspection (0x40-0x4F)
        // ================================================================
        Some(CbgrSubOpcode::DebugRef) => {
            // Dump reference metadata for debugging
            // Format: src:reg
            let src_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);
            // In debug builds, could print reference info
            let _ = src; // Suppress unused warning
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::GetTier) => {
            // Get reference tier (0=managed, 1=checked, 2=unsafe)
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let _src_reg = read_reg(state)?;

            // Interpreter uses tier 0 (managed)
            state.set_reg(dst, Value::from_i64(0));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::IsValid) => {
            // Check if reference is valid (not dangling)
            // Format: dst:reg, src:reg
            //
            // TWO models, disambiguated by the VALUE (T0846):
            //  * Int — `cbgr_check(thin_ref_ptr)`: the ADDRESS of a
            //    ThinRef structure; validate its generation+epoch
            //    against the allocation header, exactly like the AOT's
            //    verum_cbgr_check.  Yields Int 1/0 (the .vr signature
            //    returns Int).
            //  * pointer / register-ref — the legacy value model
            //    (FREED flag / register generation), yielding Bool.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src = state.get_reg(src_reg);
            if src.is_int() {
                let verdict = thin_ref_struct_check(state, src.as_i64(), false);
                state.set_reg(dst, Value::from_i64(verdict as i64));
                return Ok(DispatchResult::Continue);
            }
            let is_valid = if src.is_regular_ptr() {
                // Check CBGR FREED flag for data pointers — see
                // `verum_common::cbgr::flags::FREED` and the
                // `ALLOCATION_HEADER_FLAGS_OFFSET` canonical constant.
                let data_ptr = src.as_ptr::<u8>() as usize;
                let header_addr = data_ptr
                    .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
                if state.cbgr_allocations.contains(&header_addr) {
                    let flags = unsafe {
                        *((header_addr
                            + verum_common::layout::ALLOCATION_HEADER_FLAGS_OFFSET as usize)
                            as *const u32)
                    };
                    flags & verum_common::cbgr::flags::FREED == 0 // Valid if not freed
                } else {
                    true
                }
            } else if src.is_thin_ref() {
                state.heap.thin_ref(src).is_ok()
            } else if src.is_fat_ref() {
                !src.as_fat_ref().ptr().is_null()
            } else if is_cbgr_ref(&src) {
                // Register-based reference: check generation
                let (abs_index, generation) = decode_cbgr_ref(src);
                if generation == CBGR_NO_CHECK_GENERATION {
                    true
                } else {
                    let current_gen = state.registers.get_generation(abs_index);
                    // T0367: register-refs carry a 22-bit generation — compare
                    // via the SOLE modulo-2^22 authority.
                    regref_generation_matches(generation, current_gen)
                }
            } else {
                false
            };
            state.set_reg(dst, Value::from_bool(is_valid));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefCount) => {
            // Read the canonical rc@24 refcount from the allocation
            // header of a user pointer (T0846: rc@24 is canonical on
            // BOTH tiers — allocation stamps 1, RefRelease decrements).
            // The pre-fix arm ignored src and returned a constant 1,
            // which diverged from the AOT's header read.
            // Register-model refs have no header — they answer 1
            // (single owner), and so does an untracked address (the
            // AOT twin reads whatever is at ptr-32; the interpreter
            // will not dereference memory it does not own).
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let user = state.get_reg(src_reg).as_integer_compatible();
            let hdr = verum_common::layout::ALLOCATION_HEADER_SIZE as usize;
            let rc = if user > 0
                && (user as usize) >= hdr
                && state.cbgr_allocations.contains(&((user as usize) - hdr))
            {
                // SAFETY: membership in cbgr_allocations gates liveness;
                // rc@24 was written by cbgr_user_allocate.
                unsafe {
                    *(((user as usize) - hdr
                        + verum_common::layout::ALLOCATION_HEADER_REF_COUNT_OFFSET as usize)
                        as *const u32) as i64
                }
            } else {
                1
            };
            state.set_reg(dst, Value::from_i64(rc));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::CheckFat) | Some(CbgrSubOpcode::CheckWrite) => {
            // cbgr_check_fat(fat_ref_ptr) / cbgr_check_write(thin_ref_ptr).
            // The operand is the ADDRESS of a ThinRef/FatRef STRUCTURE
            // (a FatRef begins with its ThinRef, so the thin fields sit
            // at the same offsets): {user_ptr@0, generation@8,
            // epoch_caps@12 = epoch(high16) | caps(low16)}.  Mirrors
            // the AOT's verum_cbgr_check_fat / verum_cbgr_check_write:
            // validate generation+epoch against the allocation header;
            // CheckWrite additionally requires the WRITE bit (0x02) in
            // the caps half.  Format: dst:reg, ref_ptr:reg
            let is_write = matches!(sub_op, Some(CbgrSubOpcode::CheckWrite));
            let dst = read_reg(state)?;
            let ref_reg = read_reg(state)?;
            let ref_addr = state.get_reg(ref_reg).as_integer_compatible();
            let verdict = thin_ref_struct_check(state, ref_addr, is_write);
            state.set_reg(dst, Value::from_i64(verdict as i64));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // CBGR Management (0x50-0x5F)
        // ================================================================
        Some(CbgrSubOpcode::NewGeneration) => {
            // Advance the global generation counter and return the NEW
            // id — the Tier-0 twin of the AOT's
            // verum_ir_generation_counter (both start at 1; both hand
            // out 2, 3, … in call order).  The pre-fix arm returned
            // `epoch + 1`, which repeated the same id until an epoch
            // advance and could collide with epoch numbering (T0846).
            // Format: dst:reg
            let dst = read_reg(state)?;
            let generation = state.try_next_cbgr_generation().ok_or_else(|| {
                InterpreterError::Panic {
                    message: "CBGR generation space exhausted".into(),
                }
            })?;
            state.set_reg(dst, Value::from_i64(i64::from(generation)));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::Invalidate) => {
            // Format: src:reg
            // TWO models, disambiguated by the VALUE (T0846):
            //  * user pointer into a live bridge allocation → retire the
            //    canonical gen@8 header slot, revoking every
            //    outstanding heap reference (the cbgr.vr semantics of
            //    `cbgr_invalidate(user_ptr)`; the AOT twin is
            //    verum_cbgr_invalidate);
            //  * anything else → the legacy register-slot generation
            //    bump (references captured with the old generation
            //    fail validation on dereference).
            let src_reg = read_reg(state)?;
            let user = state.get_reg(src_reg).as_integer_compatible();
            if super::ffi_extended::cbgr_user_invalidate(state, user).is_none() {
                let abs_index = state.registers.physical_slot(state.reg_base() + u32::from(src_reg.0));
                state.registers.bump_generation(abs_index);
            }
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::EpochBegin) => {
            // Advance the global epoch and return the NEW value — the
            // read-modify-write twin of AdvanceEpoch (returns nothing)
            // + CurrentEpoch (reads only).  Carrier of
            // `cbgr_epoch_begin()`; the AOT twin advances the
            // global_epoch global.  Format: dst:reg
            let dst = read_reg(state)?;
            state.heap.advance_epoch();
            state.set_reg(dst, Value::from_i64(state.heap.epoch() as i64));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::Revoke) => {
            // cbgr_revoke(user_ptr): invalidate + deallocate in one
            // step (cbgr.vr).  Retire generation FIRST — the dealloc
            // sets FREED and releases the block.  Untracked pointers
            // are a no-op on both halves.  Format: ptr:reg (void)
            let src_reg = read_reg(state)?;
            let user = state.get_reg(src_reg).as_integer_compatible();
            super::ffi_extended::cbgr_user_deallocate(state, user);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RegisterRoot) => {
            // cbgr_register_root(user_ptr): accounting no-op — no
            // collector consumes roots on either tier (the AOT twin
            // verum_cbgr_register_root is an empty body).  The DEFINED
            // observable behaviour is: operand evaluated, no crash,
            // no value.  Format: ptr:reg (void)
            let src_reg = read_reg(state)?;
            let _ = state.get_reg(src_reg);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::RefRelease) => {
            // cbgr_ref_release(user_ptr) → new refcount: decrement the
            // canonical rc@24 slot; at 0 the allocation is freed (the
            // AOT twin's atomicrmw-sub + dealloc-on-old==1).  Untracked
            // pointers answer 0 without touching memory.
            // Format: dst:reg, ptr:reg
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let user = state.get_reg(ptr_reg).as_integer_compatible();
            let hdr = verum_common::layout::ALLOCATION_HEADER_SIZE as usize;
            let new_count = if user > 0
                && (user as usize) >= hdr
                && state.cbgr_allocations.contains(&((user as usize) - hdr))
            {
                // SAFETY: membership gates liveness; rc@24 was written
                // by cbgr_user_allocate.
                let new = unsafe {
                    let rc_ptr = ((user as usize) - hdr
                        + verum_common::layout::ALLOCATION_HEADER_REF_COUNT_OFFSET as usize)
                        as *mut u32;
                    let new = (*rc_ptr).saturating_sub(1);
                    *rc_ptr = new;
                    new
                };
                if new == 0 {
                    super::ffi_extended::cbgr_user_deallocate(state, user);
                }
                new as i64
            } else {
                0
            };
            state.set_reg(dst, Value::from_i64(new_count));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::ValidateRef) => {
            // cbgr_validate_ref(user_ptr, expected): compare the
            // allocation header's gen@8/epoch@12 against the packed
            // `generation | (epoch << 32)` pair, field by field —
            // exactly the AOT's verum_cbgr_validate_ref (which
            // truncates each half before comparing, so junk above
            // bit 47 is ignored on both tiers).
            // Format: dst:reg, ptr:reg, expected:reg
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let exp_reg = read_reg(state)?;
            let user = state.get_reg(ptr_reg).as_integer_compatible();
            let expected = state.get_reg(exp_reg).as_integer_compatible();
            let hdr = verum_common::layout::ALLOCATION_HEADER_SIZE as usize;
            let live = if user > 0
                && (user as usize) >= hdr
                && state.cbgr_allocations.contains(&((user as usize) - hdr))
            {
                // SAFETY: membership gates liveness; the fields were
                // written by cbgr_user_allocate.
                let (actual_gen, actual_epoch) = unsafe {
                    let base = (user as usize) - hdr;
                    (
                        *((base
                            + verum_common::layout::ALLOCATION_HEADER_GENERATION_OFFSET
                                as usize) as *const u32),
                        *((base
                            + verum_common::layout::ALLOCATION_HEADER_EPOCH_OFFSET as usize)
                            as *const u16),
                    )
                };
                let expected_gen = expected as u32;
                let expected_epoch = ((expected as u64) >> 32) as u16;
                actual_gen == expected_gen && actual_epoch == expected_epoch
            } else {
                false
            };
            state.set_reg(dst, Value::from_i64(live as i64));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::GetEpochCaps) => {
            // Format: dst:reg, src:reg. Read the saved packed32 snapshot;
            // an address or the current epoch is not reference metadata.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let epoch_caps = state.heap.reference_epoch_caps(state.get_reg(src_reg))?;
            state.set_reg(dst, Value::from_i64(i64::from(epoch_caps)));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::BypassBegin) => {
            // Begin CBGR bypass mode
            // Format: (no operands)
            state.cbgr_bypass_depth += 1;
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::BypassEnd) => {
            // End CBGR bypass mode
            // Format: (no operands)
            if state.cbgr_bypass_depth > 0 {
                state.cbgr_bypass_depth -= 1;
            }
            Ok(DispatchResult::Continue)
        }

        None if sub_op_byte == 0x55 => Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize,
            message: "retired CBGR statistics word cannot represent a snapshot, rebuild the module".into(),
        }),
        Some(CbgrSubOpcode::GetStats) => {
            let pc = state.pc() as usize;
            if state.module.header.version_minor < crate::format::CBGR_STATS_VERSION {
                return Err(InterpreterError::InvalidBytecode {
                    pc,
                    message: "CBGR_GET_STATS requires VBC 2.154".into(),
                });
            }
            let dst = read_operand(state, crate::encoding::decode_cbgr_stats_destination)?;
            if state.call_stack.current().is_none_or(|frame| dst.0 >= frame.reg_count) {
                return Err(InterpreterError::InvalidOperand {
                    message: format!("CBGR_GET_STATS register r{} is outside the current frame", dst.0),
                });
            }
            // VBC carries U64 in the same integer slots as I64. Keep all bits,
            // including the sign bit and values outside the inline range.
            let stats = &state.stats.cbgr_stats;
            let snapshot = state.alloc_tuple(&[
                Value::from_i64(stats.tier0_refs as i64),
                Value::from_i64(stats.tier1_refs as i64),
                Value::from_i64(stats.tier2_refs as i64),
            ])?;
            state.set_reg(dst, snapshot);
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Allocator (0x60-0x6F) — added 2026-05-02 per refactor plan.
        //
        // These are reachable Phase-1 stubs for the new
        // `CbgrSubOpcode::Alloc` / `AllocZeroed` / `Dealloc` /
        // `SecureZero` byte values.  The full Phase-4 wiring will
        // route emitting from `core/intrinsics/runtime/cbgr.vr`
        // through these handlers; until then they remain reachable
        // but unused (codegen still emits the legacy
        // `SystemSubOpcode::CbgrAlloc` 0xA0 / etc. via FfiExtended).
        // Dispatching to them now means a forward-rolled bytecode
        // file that uses the new home will execute correctly.
        // ================================================================
        // ================================================================
        // Allocator + public bridge (0x60-0x6A) — T0852: the arms below
        // migrated here from ffi_extended.rs (SystemSubOpcode::Cbgr*),
        // completing the Phase-4 re-homing this band was reserved for.
        // ================================================================
        Some(CbgrSubOpcode::Alloc) | Some(CbgrSubOpcode::AllocZeroed) => {
            // Both spellings allocate zero-initialised memory:
            // `cbgr_user_allocate` uses `alloc_zeroed` unconditionally so
            // uninitialised reads stay deterministic under the interpreter.
            // Zeroing the non-`_zeroed` spelling is a strengthening, never
            // an observable regression.  (The distinction still matters on
            // the `VERUM_CBGR_LEGACY_ALLOC` path, which reproduces the old
            // alloc/alloc_zeroed split exactly.)
            let zeroed = matches!(sub_op, Some(CbgrSubOpcode::AllocZeroed));
            let operation = AllocatingOperation::Intrinsic(if zeroed { "cbgr_alloc_zeroed" } else { "cbgr_alloc" });
            let dst = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let align_reg = read_reg(state)?;
            let raw_size = state.get_reg(size_reg).as_integer_compatible();
            let raw_align = state.get_reg(align_reg).as_integer_compatible();
            // Size/align arguments arrive from the Verum side and can be
            // garbage (bad codegen, pointer-tagged values leaking into
            // the call). Reject absurd sizes/aligns up front and return
            // the same "Err(OutOfMemory)" shape the stdlib would — the
            // caller can then surface an allocation failure instead of
            // the interpreter panicking on LayoutError.
            // 1 GiB cap — same `verum_common::layout::MAX_ALLOCATION_SIZE`
            // ceiling as every other heap path; here cast to i64 since
            // `raw_size` arrives as i64 from the Verum register file.
            const MAX_ALLOC: i64 = verum_common::layout::MAX_ALLOCATION_SIZE as i64;
            if raw_size <= 0 || raw_size > MAX_ALLOC || raw_align <= 0 || raw_align > 4096 {
                // A rejected size/align is `Err(AllocError.InvalidSize)`
                // with the offending size as the payload field — a real
                // error value whose `.message()` works.
                let err_val = make_alloc_err(state, operation, AllocationFailure::InvalidSize, raw_size)?;
                state.set_reg(dst, err_val);
                return Ok(DispatchResult::Continue);
            }
            // ONE header-model authority (T0451).  `cbgr_user_allocate`
            // lays down the 32-byte `AllocationHeader` at `user - 32`,
            // registers the HEADER address in `cbgr_allocations`, and
            // records `{base_offset, total}` in the reserved word so the
            // exact `Layout` is reconstructible at free time.  Layouts
            // that overflow `isize::MAX` (adversarial bytecode requesting
            // a near-max size) return 0 rather than panicking the
            // interpreter — the same OOM-equivalent the null-pointer
            // branch modelled before.
            let legacy = cbgr_legacy_alloc();
            let ptr = if legacy {
                cbgr_legacy_allocate(state, raw_size, raw_align, zeroed)
            } else {
                cbgr_user_allocate(state, raw_size, raw_align)
            };
            if ptr == 0 {
                // Out of memory is `Err(AllocError.OutOfMemory{requested})`
                // — a real two-level variant. The ledger row that said
                // "payload stays nil because this handler does not
                // consult the type tables" is discharged: the type index
                // links the error to its declared variant and payload.
                let err_val = make_alloc_err(state, operation, AllocationFailure::OutOfMemory, raw_size)?;
                state.set_reg(dst, err_val);
                return Ok(DispatchResult::Continue);
            }
            // Report the generation/epoch the header actually carries —
            // reading them back keeps the returned tuple and the in-memory
            // header from ever drifting apart.  The legacy path has no
            // header to read, so it keeps synthesising the old constants.
            let (generation, epoch) = if legacy {
                (1i64, state.heap.epoch() as i64)
            } else {
                cbgr_header_generation_epoch(ptr)
            };
            // Materialise a 3-tuple matching `Pack` layout so
            // `let (ptr, g, e) = …` destructures each field at its
            // expected offset.
            let tuple_size = 3 * std::mem::size_of::<Value>();
            let tuple_obj =
                state
                    .heap
                    .alloc_with_init(crate::types::TypeId::TUPLE, tuple_size, |_data| {})?;
            let tuple_data = tuple_obj.data_ptr() as *mut Value;
            unsafe {
                std::ptr::write(tuple_data.add(0), Value::from_i64(ptr as i64));
                std::ptr::write(tuple_data.add(1), Value::from_i64(generation));
                std::ptr::write(tuple_data.add(2), Value::from_i64(epoch));
            }
            let tuple_val = Value::from_ptr(tuple_obj.as_ptr());

            // Wrap in Ok(tuple) via the canonical Result builder —
            // tag drawn from `RESULT_VARIANT_LAYOUT`, layout
            // bit-equivalent to `MakeVariant` so user code's
            // `let Ok(t) = …` destructures correctly.
            let ok_val = super::method_dispatch::make_result_variant(
                state,
                verum_common::well_known_types::result_success_tag(),
                tuple_val,
            )?;
            state.set_reg(dst, ok_val);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::Dealloc) => {
            let _dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let _size_reg = read_reg(state)?;
            let _align_reg = read_reg(state)?;
            // T0451: this used to be an unconditional leak, justified by
            // "the interpreter has no way to match the exact Layout passed
            // at allocation time without carrying extra metadata".  With
            // the header model that justification is gone: every block is
            // self-describing (`{base_offset, total}` in the header's
            // reserved word), so the exact `Layout` IS reconstructible.
            //

            // `cbgr_user_deallocate` also sets the FREED flag and removes
            // the header address from `cbgr_allocations`, which is what
            // makes `increment_generation` and the use-after-free probes
            // observe a real transition instead of writing through a
            // header that never existed.  It is defensively a no-op on 0,
            // on untracked pointers, and on double-free (the tracked-set
            // removal is the gate), so the leak-over-double-free safety
            // property the old comment cared about is preserved.
            if !cbgr_legacy_alloc() {
                let user = state.get_reg(ptr_reg).as_integer_compatible();
                cbgr_user_deallocate(state, user);
            }
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::SecureZero) => {
            // Format: dst_ptr:reg, size:reg
            //

            // Volatile zero of `size` bytes at `dst_ptr`. In the
            // interpreter the volatile property is moot — there's no
            // optimiser pass that could elide writes — so we just
            // perform `write_volatile` on each byte to mirror the
            // ABI contract that the AOT path enforces.
            //

            // Audit: `tls-quic-security-audit spec` §2
            // Action #2.
            let dst_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            // MEM-BULK-ADDR-DUAL-1: dual int-or-pointer extraction (see
            // CMemcpy above).
            let dst_ptr = value_as_addr(super::cbgr_helpers::resolve_arg_value(state, state.get_reg(dst_reg))?) as *mut u8;
            let size_raw = state.get_reg(size_reg).as_i64();

            // SECURITY: same bounds discipline as `CMemset`.
            if size_raw < 0 || (size_raw as u64) > MAX_FFI_ALLOCATION_SIZE as u64 {
                return Err(InterpreterError::InvalidOperand {
                    message: format!(
                        "CSecureZero: size {} exceeds maximum {} or is negative",
                        size_raw, MAX_FFI_ALLOCATION_SIZE
                    ),
                });
            }
            let size = size_raw as usize;

            if !dst_ptr.is_null() {
                // SAFETY: the unsafe raw intrinsic's caller supplies the
                // writable extent, bounded above before entering this loop.
                unsafe { zero_volatile(dst_ptr, size); }
            }
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::ReallocInternal) => {
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let old_size_reg = read_reg(state)?;
            let new_size_reg = read_reg(state)?;
            let align_reg = read_reg(state)?;
            let old_ptr = state.get_reg(ptr_reg).as_integer_compatible();
            let old_size = state.get_reg(old_size_reg).as_integer_compatible();
            let new_size = state.get_reg(new_size_reg).as_integer_compatible();
            let raw_align = state.get_reg(align_reg).as_integer_compatible();
            const MAX_ALLOC: i64 = verum_common::layout::MAX_ALLOCATION_SIZE as i64;
            if new_size <= 0 || new_size > MAX_ALLOC || raw_align <= 0 || raw_align > 4096
                || !super::ffi_extended::can_relocate_heap_slot(state, old_ptr as usize, old_size.min(new_size)) {
                let err_val = make_alloc_err(
                    state, AllocatingOperation::Intrinsic("cbgr_realloc"),
                    AllocationFailure::InvalidSize, new_size,
                )?;
                state.set_reg(dst, err_val);
                return Ok(DispatchResult::Continue);
            }
            // T0451: header-model allocation, same ONE authority as
            // CbgrAlloc.  The copy is driven by the caller-supplied
            // `old_size` (not the header's) so this keeps working for an
            // old pointer that never came from the bridge — e.g. bytecode
            // that reallocs a block obtained some other way.
            let legacy = cbgr_legacy_alloc();
            let ptr = if legacy {
                cbgr_legacy_allocate(state, new_size, raw_align, false)
            } else {
                cbgr_user_allocate(state, new_size, raw_align)
            };
            if ptr == 0 {
                // The .vr contract is Result<(ptr, gen, epoch), AllocError> —
                // a bare nil desynced the caller's match (T0463), and an
                // Err(nil) payload exploded on `e.message()` (T0846).
                let err_val = make_alloc_err(
                    state, AllocatingOperation::Intrinsic("cbgr_realloc"),
                    AllocationFailure::OutOfMemory, new_size,
                )?;
                state.set_reg(dst, err_val);
                return Ok(DispatchResult::Continue);
            }
            // Preserve min(old, new) bytes from the previous block.
            if old_ptr != 0 && old_size > 0 {
                let copy = (old_size.min(new_size)) as usize;
                // SAFETY: caller-supplied old block; the copy length is
                // bounded by both the old and the fresh allocation sizes.
                unsafe {
                    std::ptr::copy_nonoverlapping(
                        old_ptr as usize as *const u8,
                        ptr as usize as *mut u8,
                        copy,
                    );
                }
            }
            // Release the old block once its contents are safe.  This is a
            // no-op unless the old pointer was itself a tracked bridge
            // allocation, so an untracked old pointer keeps the historical
            // leak-over-double-free behaviour instead of freeing memory we
            // do not own.
            if !legacy {
                super::ffi_extended::relocate_heap_slot(state, old_ptr as usize, ptr as usize);
                cbgr_user_deallocate(state, old_ptr);
            }
            let (generation, epoch) = if legacy {
                (1i64, state.heap.epoch() as i64)
            } else {
                cbgr_header_generation_epoch(ptr)
            };
            let tuple_size = 3 * std::mem::size_of::<Value>();
            let tuple_obj =
                state
                    .heap
                    .alloc_with_init(crate::types::TypeId::TUPLE, tuple_size, |_data| {})?;
            let tuple_data = tuple_obj.data_ptr() as *mut Value;
            unsafe {
                std::ptr::write(tuple_data.add(0), Value::from_i64(ptr as i64));
                std::ptr::write(tuple_data.add(1), Value::from_i64(generation));
                std::ptr::write(tuple_data.add(2), Value::from_i64(epoch));
            }
            let tuple_val = Value::from_ptr(tuple_obj.as_ptr());
            let ok_val = super::method_dispatch::make_result_variant(
                state,
                verum_common::well_known_types::result_success_tag(),
                tuple_val,
            )?;
            state.set_reg(dst, ok_val);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::AllocateUser) => {
            let dst = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let align_reg = read_reg(state)?;
            let raw_size = state.get_reg(size_reg).as_integer_compatible();
            let raw_align = state.get_reg(align_reg).as_integer_compatible();
            let user = cbgr_user_allocate(state, raw_size, raw_align);
            state.set_reg(dst, Value::from_i64(user));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::DeallocUser) => {
            let _dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let user = state.get_reg(ptr_reg).as_integer_compatible();
            cbgr_user_deallocate(state, user);
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::ReallocUser) => {
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let new_size_reg = read_reg(state)?;
            let user = state.get_reg(ptr_reg).as_integer_compatible();
            let new_size = state.get_reg(new_size_reg).as_integer_compatible();
            let result = cbgr_user_realloc(state, user, new_size);
            state.set_reg(dst, Value::from_i64(result));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::ValidateBool) => {
            let dst = read_reg(state)?;
            let ref_reg = read_reg(state)?;
            let ref_val = state.get_reg(ref_reg);
            let verdict = super::cbgr::validate_ref_bool(state, ref_val);
            state.set_reg(dst, Value::from_bool(verdict));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::GetHeader) => {
            // get_header_from_ptr(user_ptr): recover the CBGR AllocationHeader
            // that precedes user data by a FIXED ALLOCATION_HEADER_SIZE bytes.
            // Format: dst:reg, ptr:reg  (exactly 2 regs — NOT PtrSub's 3).
            //
            // Mirrors `AllocationHeader.from_user_ptr` (core/mem/header.vr).
            // The offset is a fixed 32-byte constant, NOT element-scaled —
            // distinct from PtrSub (0x64), whose byte this lowering used to
            // squat (T0425).
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;

            let addr = value_as_addr(state.get_reg(ptr_reg));
            let header_addr = addr
                .checked_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize)
                .ok_or(InterpreterError::IntegerOverflow {
                    operation: "CbgrGetHeader",
                })?;
            // Int-tagged address — same rationale as PtrSub/PtrAdd: a
            // pointer-tagged interior address becomes a droppable-looking
            // heap object and DropRef chases bytes as a header.
            state.set_reg(dst, Value::from_i64(header_addr as i64));
            Ok(DispatchResult::Continue)
        }

        Some(CbgrSubOpcode::GetGenerationUser) => {
            // cbgr_get_generation(user_ptr): *(u32*)(ptr - 32 + gen@8).
            // Format: dst:reg, ptr:reg.
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;

            let addr = value_as_addr(state.get_reg(ptr_reg));
            let gen_addr = addr
                .checked_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize)
                .map(|h| h + verum_common::layout::ALLOCATION_HEADER_GENERATION_OFFSET as usize)
                .ok_or(InterpreterError::IntegerOverflow {
                    operation: "CbgrGetGeneration",
                })?;
            // SAFETY: the caller contract (unsafe intrinsic) requires a
            // live CBGR user pointer; the header precedes it by
            // construction of both tiers' allocators.
            let generation = unsafe { *(gen_addr as *const u32) };
            state.set_reg(dst, Value::from_i64(generation as i64));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Unimplemented sub-opcodes
        // ================================================================
        None => Err(InterpreterError::NotImplemented {
            feature: "cbgr_extended sub-opcode",
            opcode: Some(Opcode::CbgrExtended),
        }),
    }
}

// ============================================================================
// T0108 — Tier-0 typed-pointer provenance regression pins
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FunctionId;
    use crate::instruction::Instruction;
    use crate::module::{FunctionDescriptor, VbcModule};
    use std::sync::Arc;

    const REGS: u16 = 16;

    /// **End-to-end pin.**  Real bytecode, real allocator, real interpreter
    /// loop: `cbgr_allocate` (`CbgrAllocateUser`, which hands back an
    /// Int-tagged user pointer) then `DerefMut` then `Deref`, and the
    /// returned value must be the one that was written.
    ///
    /// The unit pins below register an extent by hand, which encodes an
    /// assumption about what the allocator does; this one holds the
    /// allocator and the handlers to the same story.  Pre-fix the `DerefMut`
    /// wrote nothing and the `Deref` returned the pointer, so this returns
    /// an address rather than 12345 — the assertion reads the value back,
    /// which is the only way to tell a working store from a no-op.
    ///
    /// It lives here rather than in `codegen/tests_execution.rs` (whose
    /// helpers this mirrors) because `codegen` is an optional feature and
    /// `interpreter/` is compiled under every feature set.
    #[test]
    fn end_to_end_cbgr_alloc_then_ptr_write_then_ptr_read_returns_the_written_value() {
        let mut module = VbcModule::new("t0108_end_to_end".to_string());
        let mut bytecode = Vec::new();
        for instr in &[
            Instruction::LoadI {
                dst: Reg(1),
                value: 32,
            },
            Instruction::LoadI {
                dst: Reg(2),
                value: 8,
            },
            // r0 = cbgr_allocate(32, 8) — Int-tagged user pointer.
            Instruction::CbgrExtended {
                sub_op: crate::instruction::CbgrSubOpcode::AllocateUser as u8,
                operands: vec![0, 1, 2],
            },
            Instruction::LoadI {
                dst: Reg(3),
                value: 12345,
            },
            // *r0 = 12345   (this is the store that used to vanish)
            Instruction::DerefMut {
                ref_reg: Reg(0),
                value: Reg(3),
            },
            // r4 = *r0
            Instruction::Deref {
                dst: Reg(4),
                ref_reg: Reg(0),
            },
            Instruction::Ret { value: Reg(4) },
        ] {
            crate::bytecode::encode_instruction(instr, &mut bytecode);
        }
        let bytecode_offset = module.bytecode.len() as u32;
        let bytecode_length = bytecode.len() as u32;
        module.bytecode.extend(bytecode);

        let name = module.intern_string("main");
        let mut desc = FunctionDescriptor::new(name);
        desc.register_count = REGS;
        desc.bytecode_offset = bytecode_offset;
        desc.bytecode_length = bytecode_length;
        module.add_function(desc);

        let result = crate::interpreter::Interpreter::new(Arc::new(module))
            .run_main()
            .expect("execution failed");
        assert_eq!(
            result.try_as_i64(),
            Some(12345),
            "ptr_read must return the value ptr_write stored, not the pointer",
        );
    }

    /// A state whose current frame's bytecode IS `operands`, so the handler
    /// under test decodes exactly those register bytes off the instruction
    /// stream — the real operand path, not a hand-fed shortcut.
    fn state_over_operands(operands: &[u8]) -> InterpreterState {
        let mut module = VbcModule::new("t0108_bridge_provenance".to_string());
        let offset = module.append_bytecode(operands);
        let name = module.intern_string("t0108_probe");
        let desc = FunctionDescriptor {
            id: FunctionId(0),
            name,
            bytecode_offset: offset,
            bytecode_length: operands.len() as u32,
            register_count: REGS,
            ..FunctionDescriptor::default()
        };
        module.add_function(desc);

        let mut state = InterpreterState::new(Arc::new(module));
        state.registers.push_frame(REGS);
        state
            .call_stack
            .push_frame(FunctionId(0), REGS, 0, Reg(0))
            .expect("frame");
        state.set_pc(0);
        state
    }

    /// A live bridge allocation, registered exactly the way
    /// `cbgr_user_allocate` registers one: the header address in
    /// `cbgr_allocations`, the payload extent in `cbgr_bridge_extents`.
    /// Returns the user pointer.
    ///
    /// The block is deliberately leaked for the test's lifetime — the
    /// assertions read the payload after the handler has run, so freeing it
    /// would be the use-after-free these pins exist to rule out.
    fn register_bridge_block(state: &mut InterpreterState, size: usize) -> usize {
        let hdr = verum_common::layout::ALLOCATION_HEADER_SIZE as usize;
        let layout = std::alloc::Layout::from_size_align(hdr + size, 8).unwrap();
        // SAFETY: non-zero size, valid alignment.
        let base = unsafe { std::alloc::alloc_zeroed(layout) } as usize;
        assert!(base != 0, "allocation failed");
        let user = base + hdr;
        state.cbgr_allocations.insert(base);
        state.cbgr_bridge_extents.insert(user, size);
        user
    }

    /// **The defect this task closes.**  `ptr_write` over a `cbgr_allocate`
    /// bridge block lowers to `DerefMut` with the user pointer Int-tagged.
    /// Before the bridge arm existed the handler's `if/else if` chain simply
    /// ended for that shape: nothing was written, no error was raised, and
    /// the following `ptr_read` (`Deref`) returned the POINTER — a program
    /// that stored nothing and reported success.
    #[test]
    fn ptr_write_then_ptr_read_observes_the_store_over_a_bridge_allocation() {
        // DerefMut: [ref_reg=1, value_reg=2]; Deref: [dst_reg=3, src_reg=1].
        let mut state = state_over_operands(&[1, 2, 3, 1]);
        let user = register_bridge_block(&mut state, 32);
        state.set_reg(Reg(1), Value::from_i64(user as i64));
        state.set_reg(Reg(2), Value::from_i64(12345));

        handle_deref_mut(&mut state).expect("write");

        // The store is REAL memory, observable as flat bytes — the same
        // bytes an AOT `DerefMut` of this program lays down (probed:
        // `load_byte(a)` == 57 == 12345 & 0xFF under both tiers). Pre-fix
        // these bytes stayed zero.
        // SAFETY: `user` addresses a live 32-byte payload from
        // `register_bridge_block`.
        let raw = unsafe { std::ptr::read_unaligned(user as *const u64) };
        assert_eq!(raw, 12345, "ptr_write must land flat bytes in the payload");

        handle_deref(&mut state).expect("read");
        assert_eq!(
            state.get_reg(Reg(3)).as_i64(),
            12345,
            "ptr_read must observe the store, not echo the pointer",
        );
    }

    /// The pin's own domain: `law_ptr_write_read_round_trip_over_extremes`
    /// samples the signed-64 boundary set, and every value beyond 2^47 leaves
    /// `Value`'s inline payload (`from_i64` boxes it).  Storing flat bits and
    /// rebuilding with `from_i64` round-trips all of them exactly; storing the
    /// NaN box would not have been readable back (`i64::MAX` has the same bit
    /// pattern as a box header).
    #[test]
    fn bridge_round_trip_is_exact_over_the_signed_64_extremes() {
        for v in [
            0_i64,
            1,
            -1,
            6148914691236517205,
            -6148914691236517206,
            i64::MAX,
            i64::MIN,
        ] {
            let mut state = state_over_operands(&[1, 2, 3, 1]);
            let user = register_bridge_block(&mut state, 32);
            state.set_reg(Reg(1), Value::from_i64(user as i64));
            state.set_reg(Reg(2), Value::from_i64(v));
            handle_deref_mut(&mut state).expect("write");
            handle_deref(&mut state).expect("read");
            assert_eq!(state.get_reg(Reg(3)).as_i64(), v, "round trip of {v}");
        }
    }

    /// Interior slots, not just the base pointer: `ptr_write(ptr_offset(p, i))`
    /// is the ordinary buffer idiom, and it reaches the handler as an address
    /// that is not a key of any allocation table.  The extent index is what
    /// makes it resolvable; a base-pointer-only membership test would leave
    /// every interior write a silent no-op.
    #[test]
    fn interior_bridge_slots_are_writable_and_independent() {
        // DerefMut [r1<-r2]; DerefMut [r4<-r5]; Deref [r3 <- *r4].
        let mut state = state_over_operands(&[1, 2, 4, 5, 3, 4]);
        let user = register_bridge_block(&mut state, 32);
        state.set_reg(Reg(1), Value::from_i64(user as i64));
        state.set_reg(Reg(2), Value::from_i64(111));
        state.set_reg(Reg(4), Value::from_i64((user + 8) as i64));
        state.set_reg(Reg(5), Value::from_i64(222));

        handle_deref_mut(&mut state).expect("write base");
        handle_deref_mut(&mut state).expect("write interior");
        handle_deref(&mut state).expect("read interior");

        assert_eq!(state.get_reg(Reg(3)).as_i64(), 222, "interior slot");
        // SAFETY: slot 0 lies inside the live 32-byte payload.
        let base = unsafe { std::ptr::read_unaligned(user as *const u64) };
        assert_eq!(base, 111, "the interior write must not disturb slot 0");
    }

    /// An Int-tagged value that is NOT a bridge address keeps its historical
    /// meaning — the identity fallback for plain integers/unit is load-bearing
    /// and the provenance arm must not capture it.
    #[test]
    fn plain_integers_keep_the_identity_deref() {
        let mut state = state_over_operands(&[3, 1]);
        let _ = register_bridge_block(&mut state, 32);
        state.set_reg(Reg(1), Value::from_i64(42));
        handle_deref(&mut state).expect("read");
        assert_eq!(state.get_reg(Reg(3)).as_i64(), 42);
    }

    /// A non-scalar payload has no honest packed representation: its NaN box
    /// is a tag into interpreter-private storage and the flat/boxed ambiguity
    /// is undecidable on read-back.  Reporting beats storing something the
    /// matching `ptr_read` would decode as garbage — and beats the silent
    /// no-op this replaced.
    #[test]
    fn non_scalar_bridge_store_reports_instead_of_corrupting() {
        let mut state = state_over_operands(&[1, 2]);
        let user = register_bridge_block(&mut state, 32);
        state.set_reg(Reg(1), Value::from_i64(user as i64));
        state.set_reg(Reg(2), Value::from_ptr(0x1000_usize as *mut u8));
        let err = handle_deref_mut(&mut state).expect_err("non-scalar store must report");
        assert!(
            matches!(err, InterpreterError::InvalidOperand { .. }),
            "expected InvalidOperand, got {err:?}",
        );
    }

    /// An 8-byte access whose tail leaves the block is out of bounds, not a
    /// truncated write.
    #[test]
    fn bridge_access_past_the_payload_end_reports() {
        let mut state = state_over_operands(&[1, 2]);
        let user = register_bridge_block(&mut state, 12);
        state.set_reg(Reg(1), Value::from_i64((user + 8) as i64));
        state.set_reg(Reg(2), Value::from_i64(1));
        let err = handle_deref_mut(&mut state).expect_err("must report");
        assert!(matches!(err, InterpreterError::InvalidOperand { .. }));
    }
}
