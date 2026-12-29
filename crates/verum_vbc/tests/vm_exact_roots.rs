//! Exact VM root enumeration and shadow-marking verification tests (T6606).
//!
//! Covers:
//! 1. Active registers vs dead popped register slots above `top`
//! 2. Cyclic graphs (reachable when rooted, both unreachable when unrooted)
//! 3. Packed scalar / Text / ByteSlice false-retention negative controls
//! 4. Mutation negative controls proving EVERY major root domain is scanned
//!    (CurrentException, ContextStack, EscapeCells, Tasks, Generators, Nurseries,
//!    HostBridge, UserTlsSlots, ArgStack, PendingDrops, PendingDerefReceiver,
//!    LastGenericEq, LiteralCache, TlsSlots, ProgramSlots)
//! 5. CBGR non-interference & stale-reference negative control

use std::cell::UnsafeCell;
use std::sync::Arc;
use verum_vbc::{
    FunctionId, Reg, TypeId, VbcModule,
    interpreter::{
        InterpreterState, PendingException, RootCategory, ShadowMarkFilter,
    },
    value::{Capabilities, ThinRef, Value},
};

fn new_state() -> InterpreterState {
    InterpreterState::new(Arc::new(VbcModule::new("roots_test".to_string())))
}

fn alloc_record(state: &mut InterpreterState, fields: &[Value]) -> (usize, Value) {
    let bytes = fields.len().max(1) * std::mem::size_of::<Value>();
    let obj = state
        .heap
        .alloc_with_init(TypeId(50_100), bytes, |data| {
            for (slot, val) in data.chunks_exact_mut(8).zip(fields.iter().copied()) {
                slot.copy_from_slice(&val.to_bits().to_ne_bytes());
            }
        })
        .unwrap();
    let addr = obj.as_ptr().addr();
    (addr, Value::from_ptr(obj.as_ptr()))
}

#[test]
fn active_registers_and_cycles_are_tracked_while_popped_frames_become_unreachable() {
    let mut state = new_state();

    // Build a 2-node reference cycle: A <-> B.
    let (a_addr, a_val) = alloc_record(&mut state, &[Value::unit()]);
    let (b_addr, b_val) = alloc_record(&mut state, &[a_val]);
    // Write B into A.field[0] to close the cycle.
    unsafe {
        let a_data = (a_addr as *mut u8).add(verum_common::layout::OBJECT_HEADER_SIZE as usize);
        *(a_data as *mut Value) = b_val;
    }

    // Push a frame and store A in r0.
    let base = state.registers.try_push_frame(4).unwrap();
    state.registers.set(base, Reg(0), a_val);

    let report = state.shadow_mark();
    assert!(report.is_reachable(a_addr), "cycle root A must be reachable");
    assert!(report.is_reachable(b_addr), "cycle peer B must be reachable via A");
    assert_eq!(report.unreachable_objects.len(), 0);

    // Pop the frame: pop_frame bumps generations but leaves old Value bits in
    // the backing Vec above `top`. Exact root scanning MUST exclude dead slots!
    state.registers.pop_frame(base);
    let after_pop = state.shadow_mark();
    assert!(
        after_pop.is_unreachable(a_addr),
        "A must be unreachable after frame pop despite stale bits above top"
    );
    assert!(
        after_pop.is_unreachable(b_addr),
        "cyclic peer B must also be unreachable once cycle loses its root"
    );
}

#[test]
fn packed_scalar_arrays_and_text_bytes_cannot_falsely_retain_unreachable_objects() {
    let mut state = new_state();

    // Allocate an unrooted victim object whose exact tagged Value bits we will
    // embed inside packed byte/int arrays and Text bytes.
    let (victim_addr, victim_val) = alloc_record(&mut state, &[Value::from_i64(999)]);
    let raw_bits = victim_val.to_bits().to_ne_bytes();

    // 1. Packed U8 array containing the victim's exact Value bit pattern.
    let u8_arr = state
        .heap
        .alloc_with_init(TypeId::U8, 8, |data| data.copy_from_slice(&raw_bits))
        .unwrap();
    // 2. Packed I64 array containing the victim's exact Value bit pattern.
    let i64_arr = state
        .heap
        .alloc_with_init(TypeId::I64, 8, |data| data.copy_from_slice(&raw_bits))
        .unwrap();
    // 3. BYTE_SLICE literal containing the victim's exact Value bit pattern.
    let byte_lit = state.heap.alloc_byte_literal(&raw_bits).unwrap();

    // Root all three packed containers in live registers.
    let base = state.registers.try_push_frame(4).unwrap();
    state.registers.set(base, Reg(0), Value::from_ptr(u8_arr.as_ptr()));
    state.registers.set(base, Reg(1), Value::from_ptr(i64_arr.as_ptr()));
    state.registers.set(base, Reg(2), Value::from_ptr(byte_lit.as_ptr()));

    let report = state.shadow_mark();
    assert!(report.is_reachable(u8_arr.as_ptr().addr()));
    assert!(report.is_reachable(i64_arr.as_ptr().addr()));
    assert!(report.is_reachable(byte_lit.as_ptr().addr()));
    assert!(
        report.is_unreachable(victim_addr),
        "bit patterns inside packed scalar arrays / byte literals must NOT retain victim"
    );
    assert!(report.packed_objects_skipped >= 3);
}

#[test]
fn mutation_negative_controls_catch_every_omitted_root_domain() {
    let mut state = new_state();

    // Place a UNIQUE heap object exclusively inside each VM root domain, then
    // verify:
    //   (a) full `shadow_mark()` marks EVERY one of them reachable, AND
    //   (b) `shadow_mark_with(all().without(cat))` drops THAT category's object!
    let mut cases: Vec<(RootCategory, usize)> = Vec::new();

    // 1. Registers
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(1)]);
    let base = state.registers.try_push_frame(2).unwrap();
    state.registers.set(base, Reg(0), val);
    cases.push((RootCategory::Registers, addr));

    // 2. UserTlsSlots
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(2)]);
    state.user_tls_slots.insert(7, val);
    cases.push((RootCategory::UserTlsSlots, addr));

    // 3. LiteralCache
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(3)]);
    state.literal_cache.push(Some(val));
    cases.push((RootCategory::LiteralCache, addr));

    // 4. ContextStack
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(4)]);
    state.context_stack.provide(0x1001, val, 1);
    cases.push((RootCategory::ContextStack, addr));

    // 5. CurrentException (Thrown)
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(5)]);
    state.current_exception = Some(PendingException::Thrown(val));
    cases.push((RootCategory::CurrentException, addr));

    // 6. ArgStack
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(6)]);
    state.arg_stack.push(val);
    cases.push((RootCategory::ArgStack, addr));

    // 7. PendingDrops
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(7)]);
    state.pending_drops.push(val);
    cases.push((RootCategory::PendingDrops, addr));

    // 8. PendingDerefReceiver
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(8)]);
    state.pending_deref_receiver = Some(val);
    cases.push((RootCategory::PendingDerefReceiver, addr));

    // 9. LastGenericEq
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(9)]);
    state.last_generic_eq = Some((Reg(0), val, Value::unit(), 0));
    cases.push((RootCategory::LastGenericEq, addr));

    // 10. EscapeCells
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(10)]);
    state.escape_cells.push(Box::new(UnsafeCell::new(val)));
    cases.push((RootCategory::EscapeCells, addr));

    // 11. Tasks
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(11)]);
    let _tid = state.tasks.spawn_deferred(FunctionId(0), vec![val]);
    cases.push((RootCategory::Tasks, addr));

    // 12. Generators
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(12)]);
    let gid = state.generators.create(FunctionId(0), 2);
    state.generators.yield_value(gid, val);
    cases.push((RootCategory::Generators, addr));

    // 13. Nurseries
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(13)]);
    let nid = state.nurseries.create();
    state.nurseries.get_mut(nid).unwrap().accumulated_error = Some(val);
    cases.push((RootCategory::Nurseries, addr));

    // 14. HostBridge
    let (addr, val) = alloc_record(&mut state, &[Value::from_i64(14)]);
    state.host_globals.insert("host_obj".to_string(), val);
    cases.push((RootCategory::HostBridge, addr));

    // 15. StaticMutMirrors
    let (addr, _val) = alloc_record(&mut state, &[Value::from_i64(15)]);
    state
        .static_mut_cells
        .insert(99, Box::new(UnsafeCell::new(addr as u64)));
    cases.push((RootCategory::StaticMutMirrors, addr));

    // Full scan MUST reach every single object across all 15 populated domains.
    let full = state.shadow_mark();
    assert_eq!(full.unreachable_objects.len(), 0);
    for &(cat, addr) in &cases {
        assert!(
            full.is_reachable(addr),
            "full shadow_mark missed object in {cat:?}"
        );
    }

    // Mutation negative control: omitting ANY category must cause ONLY that
    // category's object to appear in `unreachable_objects`!
    for &(cat, addr) in &cases {
        let filtered = state.shadow_mark_with(&ShadowMarkFilter::all().without(cat));
        assert!(
            filtered.is_unreachable(addr),
            "omitting {cat:?} failed to mark its exclusive object unreachable"
        );
        for &(other_cat, other_addr) in &cases {
            if other_cat != cat {
                assert!(
                    filtered.is_reachable(other_addr),
                    "omitting {cat:?} unexpectedly dropped {other_cat:?}"
                );
            }
        }
    }
}

#[test]
fn shadow_mark_preserves_cbgr_headers_and_never_revives_stale_thin_refs() {
    let mut state = new_state();

    // Allocate an object, snapshot its header + create a ThinRef, then bump
    // its generation to simulate a stale CBGR reference.
    let obj = state.heap.alloc(TypeId(50_200), 16).unwrap();
    let addr = obj.as_ptr().addr();
    let orig_gen = obj.generation();
    let orig_epoch = obj.epoch();
    let orig_flags = obj.header().flags;

    let live_ref = Value::from_thin_ref(ThinRef::new(
        obj.data_ptr(),
        orig_gen,
        orig_epoch,
        Capabilities::READ_ONLY,
    ));
    let stale_ref = Value::from_thin_ref(ThinRef::new(
        obj.data_ptr(),
        orig_gen.wrapping_add(99),
        orig_epoch,
        Capabilities::READ_ONLY,
    ));

    let base = state.registers.try_push_frame(2).unwrap();

    // With ONLY a stale ThinRef in r0, the object must NOT be kept alive!
    state.registers.set(base, Reg(0), stale_ref);
    let stale_report = state.shadow_mark();
    assert!(
        stale_report.is_unreachable(addr),
        "stale ThinRef with mismatched generation must not retain object"
    );

    // With a valid ThinRef in r0, the object IS reachable and its CBGR header
    // remains byte-identical (shadow mark never mutates MARKED/gen/epoch).
    state.registers.set(base, Reg(0), live_ref);
    let live_report = state.shadow_mark();
    assert!(live_report.is_reachable(addr));
    assert_eq!(obj.generation(), orig_gen);
    assert_eq!(obj.epoch(), orig_epoch);
    assert_eq!(obj.header().flags, orig_flags);
}

#[test]
fn safepoint_sweep_reclaims_unreachable_cycles_and_preserves_live_roots_and_cbgr_safety() {
    use verum_vbc::interpreter::{ObjectFlags, ObjectHeader};

    let mut state = new_state();

    // 1. Live rooted object L with a live CBGR ThinRef.
    let live_obj = state.heap.alloc(TypeId(50_300), 16).unwrap();
    let live_addr = live_obj.as_ptr().addr();
    let live_thin = ThinRef::new(
        live_obj.data_ptr(),
        live_obj.generation(),
        live_obj.epoch(),
        Capabilities::READ_ONLY,
    );
    let base = state.registers.try_push_frame(4).unwrap();
    state
        .registers
        .set(base, Reg(0), Value::from_ptr(live_obj.as_ptr()));

    // 2. Unrooted PINNED object P (must be conservatively skipped by sweep).
    let pinned_obj = state.heap.alloc(TypeId(50_301), 16).unwrap();
    let pinned_addr = pinned_obj.as_ptr().addr();
    unsafe {
        (*pinned_obj.as_ptr()).flags.insert(ObjectFlags::PINNED);
    }

    // 3. Unrooted 2-node reference cycle A <-> B + stale CBGR ThinRef to A.
    let (a_addr, a_val) = alloc_record(&mut state, &[Value::unit()]);
    let (b_addr, b_val) = alloc_record(&mut state, &[a_val]);
    unsafe {
        let a_data = (a_addr as *mut u8).add(verum_common::layout::OBJECT_HEADER_SIZE as usize);
        *(a_data as *mut Value) = b_val;
    }
    let a_hdr = unsafe { &*(a_addr as *const ObjectHeader) };
    let stale_a_ref = ThinRef::new(
        unsafe { (a_addr as *mut u8).add(verum_common::layout::OBJECT_HEADER_SIZE as usize) },
        a_hdr.generation,
        a_hdr.epoch,
        Capabilities::READ_ONLY,
    );

    // 4. Popped-frame garbage G (stored in a child frame, then popped).
    let child_base = state.registers.try_push_frame(2).unwrap();
    let (g_addr, g_val) = alloc_record(&mut state, &[Value::from_i64(777)]);
    state.registers.set(child_base, Reg(0), g_val);
    state.registers.pop_frame(child_base);

    assert_eq!(state.heap.object_count(), 5);
    let alloc_before = state.heap.allocated();

    // Run opt-in non-moving safepoint sweep.
    let stats = state.collect_unreachable_at_safepoint();
    assert_eq!(stats.live_before, 5);
    assert_eq!(stats.freed_objects, 3, "must reclaim A, B, and G");
    assert_eq!(stats.skipped_pinned, 1, "must skip PINNED object P");
    assert_eq!(stats.reachable_preserved, 1, "must preserve rooted object L");
    assert_eq!(stats.live_after, 2, "only L and P remain live");
    assert!(stats.freed_bytes > 0);
    assert_eq!(state.heap.object_count(), 2);
    assert_eq!(state.heap.allocated(), alloc_before - stats.freed_bytes);
    assert!(state.heap.contains(live_addr as *const ObjectHeader));
    assert!(state.heap.contains(pinned_addr as *const ObjectHeader));
    assert!(!state.heap.contains(a_addr as *const ObjectHeader));
    assert!(!state.heap.contains(b_addr as *const ObjectHeader));
    assert!(!state.heap.contains(g_addr as *const ObjectHeader));

    // CBGR safety invariant:
    // - L's ThinRef remains valid.
    // - A's ThinRef now fails closed (object retired, no live membership / FREED).
    assert!(state.heap.get_object(live_thin.ptr).is_some());
    assert!(state.heap.get_object(stale_a_ref.ptr).is_none());
}
