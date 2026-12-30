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
        InterpreterState, Object, PendingException, RootCategory, ShadowMarkFilter, ShadowMarkReport,
    },
    value::{Capabilities, ThinRef, Value},
};

fn new_state() -> InterpreterState {
    InterpreterState::new(Arc::new(VbcModule::new("roots_test".to_string())))
}

// The report is diagnostic. A test owner must decide independently when to
// retire storage, even when the allocation lies outside the VM root set.
#[track_caller]
fn audit(state: &InterpreterState) -> ShadowMarkReport {
    let snapshot = || {
        let h = &state.heap;
        let s = h.stats();
        (
            h.object_count(), h.allocated(), s.total_allocs, s.total_frees,
            s.total_bytes, s.peak_bytes, s.elided_allocs, s.elided_bytes,
            s.cbgr_validations, s.cbgr_failures, s.generation_mismatches, s.epoch_violations,
        )
    };
    let before = snapshot();
    let mark = state.shadow_mark();
    assert_eq!(snapshot(), before);
    assert_eq!(mark.total_live_objects, before.0);
    assert_eq!(mark.reachable_objects.len() + mark.unreachable_objects.len(), before.0);
    mark
}

fn owned_record(state: &mut InterpreterState, fields: &[Value]) -> Object {
    let bytes = fields.len().max(1) * std::mem::size_of::<Value>();
    state
        .heap
        .alloc_with_init(TypeId(50_100), bytes, |data| {
            for (slot, val) in data.chunks_exact_mut(8).zip(fields.iter().copied()) {
                slot.copy_from_slice(&val.to_bits().to_ne_bytes());
            }
        })
        .unwrap()
}

fn alloc_record(state: &mut InterpreterState, fields: &[Value]) -> (usize, Value) {
    let obj = owned_record(state, fields);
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
    // remains byte-identical (shadow mark never mutates flags/gen/epoch).
    state.registers.set(base, Reg(0), live_ref);
    let live_report = state.shadow_mark();
    assert!(live_report.is_reachable(addr));
    assert_eq!(obj.generation(), orig_gen);
    assert_eq!(obj.epoch(), orig_epoch);
    assert_eq!(obj.header().flags, orig_flags);
}

#[test]
fn diagnostic_preserves_cycles_and_pins_until_explicit_owner_release() {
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

    // A host pin is outside the guest root set. The host still owns its bytes.
    let mut pinned_obj = state.heap.alloc(TypeId(50_301), 16).unwrap();
    let pinned_addr = pinned_obj.as_ptr().addr();
    // SAFETY: the test owns the new object and has exclusive header access.
    unsafe { pinned_obj.header_mut() }.flags.insert(ObjectFlags::PINNED);

    // Keep both exact allocation handles independently of the root report.
    let a = owned_record(&mut state, &[Value::unit()]);
    let b = owned_record(&mut state, &[Value::from_ptr(a.as_ptr())]);
    let a_addr = a.as_ptr().addr();
    let b_addr = b.as_ptr().addr();
    // SAFETY: each record owns one initialized, aligned Value slot.
    unsafe { a.data_ptr().cast::<Value>().write(Value::from_ptr(b.as_ptr())) };
    let stale_a_ref = ThinRef::new(
        a.data_ptr(),
        a.generation(),
        a.epoch(),
        Capabilities::READ_ONLY,
    );

    // 4. Popped-frame garbage G (stored in a child frame, then popped).
    let child_base = state.registers.try_push_frame(2).unwrap();
    let g = owned_record(&mut state, &[Value::from_i64(777)]);
    let g_addr = g.as_ptr().addr();
    state.registers.set(child_base, Reg(0), Value::from_ptr(g.as_ptr()));
    state.registers.pop_frame(child_base);

    assert_eq!(state.heap.object_count(), 5);
    let alloc_before = state.heap.allocated();

    let report = audit(&state);
    assert_eq!(report.reachable_objects.len(), 1);
    assert!(report.is_reachable(live_addr));
    for addr in [pinned_addr, a_addr, b_addr, g_addr] {
        assert!(report.is_unreachable(addr));
        assert!(state.heap.contains(addr as *const ObjectHeader));
    }
    assert!(pinned_obj.header().flags.contains(ObjectFlags::PINNED));
    a.validate(stale_a_ref.generation, stale_a_ref.epoch()).unwrap();

    let frees = state.heap.stats().total_frees;
    let bytes = 3 * (verum_vbc::interpreter::OBJECT_HEADER_SIZE + std::mem::size_of::<Value>());
    // SAFETY: both private records have a single initialized slot. Break
    // both links first. G's only guest frame has already been popped.
    unsafe {
        a.data_ptr().cast::<Value>().write(Value::unit());
        b.data_ptr().cast::<Value>().write(Value::unit());
        state.heap.free(a);
        state.heap.free(b);
        state.heap.free(g);
    }
    assert_eq!(state.heap.stats().total_frees - frees, 3);
    assert_eq!(state.heap.object_count(), 2);
    assert_eq!(state.heap.allocated(), alloc_before - bytes);
    assert!(state.heap.contains(live_addr as *const ObjectHeader));
    assert!(state.heap.contains(pinned_addr as *const ObjectHeader));
    assert!(!state.heap.contains(a_addr as *const ObjectHeader));
    assert!(!state.heap.contains(b_addr as *const ObjectHeader));
    assert!(!state.heap.contains(g_addr as *const ObjectHeader));

    // CBGR safety invariant:
    // - L's ThinRef remains valid.
    // - A's ThinRef now fails closed (object retired, no live membership / FREED).
    assert!(state.heap.get_object(live_thin.ptr).is_some());
    live_obj.validate(live_thin.generation, live_thin.epoch()).unwrap();
    assert!(state.heap.get_object(stale_a_ref.ptr).is_none());
    assert!(audit(&state).is_unreachable(pinned_addr));

    state.registers.pop_frame(base);
    // SAFETY: the host relinquishes its sole pin. Both exact allocations
    // belong to this test and no guest frame will read either one again.
    unsafe {
        pinned_obj.header_mut().flags.remove(ObjectFlags::PINNED);
        state.heap.free(pinned_obj);
        state.heap.free(live_obj);
    }
    assert_eq!(state.heap.stats().total_frees - frees, 5);
    assert_eq!((state.heap.object_count(), state.heap.allocated()), (0, 0));
}

#[test]
fn allocating_loop_leaves_host_owned_storage_intact_across_polls_and_late_audits() {
    use verum_vbc::{
        FunctionDescriptor, FunctionId, Instruction,
        bytecode::encode_instruction,
        instruction::{CompareOp, UnaryIntOp},
        interpreter::Interpreter,
    };

    // Build a VBC loop that runs 600 iterations (each allocating a fresh 1-field
    // record into r2, immediately overwriting the previous one so prior objects
    // become unreachable garbage) and returns the iteration count 600.
    let mut module = VbcModule::new("allocation_loop".to_string());
    let mut bc = Vec::new();
    encode_instruction(&Instruction::LoadI { dst: Reg(0), value: 0 }, &mut bc);
    encode_instruction(&Instruction::LoadI { dst: Reg(1), value: 600 }, &mut bc);
    let loop_pc = bc.len();
    encode_instruction(
        &Instruction::CmpI { op: CompareOp::Lt, dst: Reg(3), a: Reg(0), b: Reg(1) },
        &mut bc,
    );
    let jmp_pos = bc.len();
    encode_instruction(&Instruction::JmpNot { cond: Reg(3), offset: 0 }, &mut bc);
    let jmp_end = bc.len();

    encode_instruction(
        &Instruction::New { dst: Reg(2), type_id: TypeId::UNIT.0, field_count: 1 },
        &mut bc,
    );
    encode_instruction(&Instruction::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) }, &mut bc);
    let back_start = bc.len();
    let back_delta = loop_pc as i32 - (back_start as i32 + 2);
    encode_instruction(&Instruction::Jmp { offset: back_delta }, &mut bc);
    let exit_pc = bc.len();
    let mut patched = Vec::new();
    encode_instruction(
        &Instruction::JmpNot { cond: Reg(3), offset: (exit_pc - jmp_end) as i32 },
        &mut patched,
    );
    assert_eq!(patched.len(), jmp_end - jmp_pos);
    bc[jmp_pos..jmp_end].copy_from_slice(&patched);
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut bc);

    let bc_len = bc.len() as u32;
    module.bytecode = bc;
    let name = module.intern_string("alloc_loop");
    let fid = module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name,
        params: Default::default(),
        register_count: 4,
        bytecode_offset: 0,
        bytecode_length: bc_len,
        ..Default::default()
    });

    let mut vm = Interpreter::new(Arc::new(module));
    // No register or guest root describes this independently owned record.
    let host = owned_record(&mut vm.state, &[Value::from_i64(17)]);
    let addr = host.as_ptr().addr();
    let identity = (host.generation(), host.epoch());
    let before = vm.state.heap.stats().clone();
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(600));
    let heap = &vm.state.heap;
    assert!(heap.contains(host.as_ptr()));
    host.validate(identity.0, identity.1).unwrap();
    assert_eq!(host.data_slice(), &Value::from_i64(17).to_bits().to_ne_bytes());
    assert_eq!(heap.stats().total_allocs - before.total_allocs, 600);
    // Storage may retire at a proven ownership boundary. Neither deferred
    // audit may change that accounting or reclaim the host record.
    assert_eq!(heap.object_count() as u64 + (heap.stats().total_frees - before.total_frees), 601);
    let first = audit(&vm.state);
    assert!(first.is_unreachable(addr));
    assert_eq!(audit(&vm.state).unreachable_objects, first.unreachable_objects);
    let count = heap.object_count();
    // SAFETY: the host record was never exposed to guest code.
    unsafe { vm.state.heap.free(host) };
    assert_eq!(vm.state.heap.object_count(), count - 1);
    // Explicit execution teardown is separate from individual retirements.
    vm.state.reset();
    assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), (0, 0));
}

#[test]
fn cbgr_bridge_buffer_roots_preserve_stored_heap_objects_until_deallocated() {
    use verum_vbc::interpreter::ObjectHeader;

    let mut state = new_state();
    // Allocate a VM heap record (e.g. a Text key stored inside a Map<Text, Int>
    // bucket backed by a `cbgr_allocate` bridge buffer).
    let stored = owned_record(&mut state, &[Value::from_i64(4242)]);
    let stored_addr = stored.as_ptr().addr();
    let stored_val = Value::from_ptr(stored.as_ptr());
    let other = owned_record(&mut state, &[Value::from_i64(9999)]);
    let garbage_addr = other.as_ptr().addr();

    // Simulate a live `cbgr_allocate` bridge buffer (Map.entries / List.data)
    // holding `stored_val` in an 8-byte slot while no VM register holds it.
    let mut backing = vec![0u64; 4];
    backing[1] = stored_val.to_bits();
    let base = backing.as_ptr() as usize;
    let byte_len = backing.len() * std::mem::size_of::<u64>();
    state.cbgr_bridge_extents.insert(base, byte_len);

    // Negative control: omitting CbgrBridgeBuffers drops the stored object.
    let missing = state.shadow_mark_with(
        &ShadowMarkFilter::all().without(RootCategory::CbgrBridgeBuffers),
    );
    assert!(
        !missing.reachable_objects.contains(&stored_addr),
        "negative control: omitting CbgrBridgeBuffers must miss stored object"
    );

    let marked = audit(&state);
    assert!(marked.is_reachable(stored_addr));
    assert!(marked.is_unreachable(garbage_addr));
    // SAFETY: the second allocation was never lent to the bridge.
    unsafe { state.heap.free(other) };
    assert!(state.heap.contains(stored_addr as *const ObjectHeader));
    assert!(!state.heap.contains(garbage_addr as *const ObjectHeader));

    state.cbgr_bridge_extents.remove(&base);
    backing[1] = 0;
    assert!(audit(&state).is_unreachable(stored_addr));
    // SAFETY: the only borrowed slot is cleared and its extent unregistered.
    unsafe { state.heap.free(stored) };
    assert_eq!(state.heap.stats().total_frees, 2);
    assert_eq!(state.heap.object_count(), 0);
    assert!(!state.heap.contains(stored_addr as *const ObjectHeader));
    drop(backing);
}

#[test]
fn grown_value_list_retains_transitive_fields_only_while_rooted() {
    check_list_children(false, false);
}

#[test]
fn popped_slots_do_not_retain_their_transitive_children() {
    check_list_children(true, false);
    check_list_children(true, true);
}

fn check_list_children(pop: bool, tracing: bool) {
    use verum_vbc::{
        FunctionDescriptor, Instruction, bytecode::encode_instruction, interpreter::Interpreter,
    };

    // Trigger both the first allocation and a replacement backing, then
    // leave only the static root. No active register holds a list element.
    const ITEMS: usize = 33;
    let mut module = VbcModule::new("grown_list".into());
    let mut emit = |instr| encode_instruction(&instr, &mut module.bytecode);
    emit(Instruction::NewList {
        dst: Reg(0),
        capacity_hint: 0,
    });
    for _ in 0..ITEMS {
        emit(Instruction::New {
            dst: Reg(1),
            type_id: 50100,
            field_count: 1,
        });
        emit(Instruction::New {
            dst: Reg(2),
            type_id: 50101,
            field_count: 1,
        });
        emit(Instruction::SetF {
            obj: Reg(2),
            field_idx: 0,
            value: Reg(1),
        });
        emit(Instruction::ListPush {
            list: Reg(0),
            val: Reg(2),
        });
    }
    if pop {
        emit(Instruction::ListPop {
            dst: Reg(1),
            list: Reg(0),
        });
    }
    emit(Instruction::Ret { value: Reg(0) });
    let name = module.intern_string("build");
    let id = module.add_function(FunctionDescriptor {
        name,
        register_count: 3,
        bytecode_length: module.bytecode.len() as u32,
        ..Default::default()
    });
    let mut vm = Interpreter::new(Arc::new(module));
    vm.state.config.trace_enabled = tracing;
    let list = vm.execute_function(id).unwrap();
    let state = &mut vm.state;
    state
        .static_mut_cells
        .insert(91, Box::new(UnsafeCell::new(list.to_bits())));
    let live = 2 + 2 * (ITEMS - usize::from(pop));
    let marked = state.shadow_mark();
    assert_eq!(marked.reachable_objects.len(), live);
    let excluded = ShadowMarkFilter::all().without(RootCategory::StaticMutMirrors);
    assert!(
        state
            .shadow_mark_with(&excluded)
            .reachable_objects
            .is_empty()
    );
    assert_eq!(audit(state).reachable_objects, marked.reachable_objects);
    state.static_mut_cells.clear();
    let released = audit(state);
    assert!(released.reachable_objects.is_empty());
    assert_eq!(released.total_live_objects, marked.total_live_objects);
    // The VM owns the generated list and the entire execution ends here.
    state.reset();
    assert_eq!((state.heap.object_count(), state.heap.allocated()), (0, 0));
}

#[test]
fn raw_unit_payload_is_not_a_value_array() {
    let mut state = new_state();
    let (addr, value) = alloc_record(&mut state, &[Value::unit()]);
    let bytes = value.to_bits().to_ne_bytes();
    let raw = state
        .heap
        .alloc_with_init(TypeId::UNIT, bytes.len(), |data| {
            data.copy_from_slice(&bytes);
        })
        .unwrap();
    state
        .literal_cache
        .push(Some(Value::from_ptr(raw.as_ptr())));
    let report = state.shadow_mark();
    assert!(report.is_reachable(raw.as_ptr().addr()));
    assert!(report.is_unreachable(addr));
}

#[test]
fn reallocation_preserves_the_distinction_between_words_and_raw_bits() {
    check_reallocated_unit(false);
}

#[test]
fn clone_preserves_reallocated_unit_slots_but_does_not_trace_raw_bits() {
    check_reallocated_unit(true);
}

fn check_reallocated_unit(clone: bool) {
    use verum_vbc::{
        FunctionDescriptor, Instruction, bytecode::encode_instruction, instruction::MemSubOpcode,
        interpreter::Interpreter, module::ParamDescriptor,
    };

    let mut module = VbcModule::new("array_resize".into());
    let name = module.intern_string("resize");
    for op in [
        Instruction::LoadI {
            dst: Reg(1),
            value: 8,
        },
        Instruction::LoadI {
            dst: Reg(2),
            value: 24,
        },
        Instruction::MemExtended {
            sub_op: MemSubOpcode::Realloc as u8,
            operands: vec![3, 0, 1, 2, 1],
        },
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    let value = if clone {
        encode_instruction(
            &Instruction::Clone {
                dst: Reg(0),
                src: Reg(3),
            },
            &mut module.bytecode,
        );
        Reg(0)
    } else {
        Reg(3)
    };
    encode_instruction(&Instruction::Ret { value }, &mut module.bytecode);
    let id = module.add_function(FunctionDescriptor {
        name,
        params: [ParamDescriptor::default()].into_iter().collect(),
        register_count: 4,
        bytecode_length: module.bytecode.len() as u32,
        ..Default::default()
    });
    let module = Arc::new(module);
    for slots in [false, true] {
        let mut vm = Interpreter::new(module.clone());
        let (child, value) = alloc_record(&mut vm.state, &[Value::unit()]);
        let bits = value.to_bits().to_ne_bytes();
        let src = if slots {
            vm.state.heap.alloc_array(TypeId::UNIT, 1).unwrap()
        } else {
            vm.state.heap.alloc(TypeId::UNIT, bits.len()).unwrap()
        };
        // SAFETY: newly allocated exclusive storage of exactly one word.
        unsafe {
            src.data_ptr()
                .copy_from_nonoverlapping(bits.as_ptr(), bits.len())
        };
        let result = vm
            .execute_function_with_args(id, &[Value::from_ptr(src.as_ptr())])
            .unwrap();
        vm.state.literal_cache.push(Some(result));
        let marked = vm.state.shadow_mark();
        assert!(!marked.is_reachable(src.as_ptr().addr()));
        assert_eq!(marked.is_reachable(child), slots);
        // The original and the intermediate allocation cannot keep the
        // record alive. Only the returned storage remains rooted.
        assert_eq!(marked.reachable_objects.len(), 1 + usize::from(slots));
        assert!(marked.is_reachable(result.as_ptr::<u8>().addr()));
        assert_eq!(audit(&vm.state).is_reachable(child), slots);
        vm.state.literal_cache.pop();
        assert!(audit(&vm.state).reachable_objects.is_empty());
        vm.state.reset();
        assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), (0, 0));
    }
}

fn byte_list_vm(program: &[verum_vbc::Instruction]) -> verum_vbc::interpreter::Interpreter {
    use verum_vbc::{
        FunctionDescriptor, bytecode::encode_instruction, interpreter::Interpreter,
        module::ParamDescriptor,
    };

    let mut module = VbcModule::new("packed_byte_roots".into());
    let name = module.intern_string("packed");
    for op in program {
        encode_instruction(op, &mut module.bytecode);
    }
    module.add_function(FunctionDescriptor {
        name,
        params: [ParamDescriptor::default()].into_iter().collect(),
        register_count: 6,
        bytecode_length: module.bytecode.len() as u32,
        ..Default::default()
    });
    Interpreter::new(Arc::new(module))
}

#[test]
fn byte_list_identical_bits_follow_producer_even_after_clone_and_slot_reuse() {
    use verum_vbc::{Instruction as I, interpreter::ObjectFlags};

    let mut vm = byte_list_vm(&[
        I::Clone {
            dst: Reg(1),
            src: Reg(0),
        },
        I::Ret { value: Reg(1) },
    ]);
    let backing = vm.state.heap.alloc(TypeId::BYTE_LIST, 8).unwrap();
    let target = backing.as_ptr().addr();
    for address in [
        Value::from_ptr(backing.as_ptr()),
        Value::from_i64(backing.data_ptr().addr() as i64),
    ] {
        let words = [Value::from_i64(8), Value::from_i64(8), address];
        let mut previous = None;
        for descriptor in [false, true, false] {
            let source = if descriptor {
                vm.state.heap.alloc_array(TypeId::BYTE_LIST, 3).unwrap()
            } else {
                vm.state.heap.alloc(TypeId::BYTE_LIST, 24).unwrap()
            };
            if let Some((ptr, generation)) = previous {
                assert_eq!(ptr, source.as_ptr().addr());
                assert_ne!(generation, source.header().generation);
            }
            // SAFETY: both fresh allocations contain exactly 24 writable bytes.
            unsafe {
                source
                    .data_ptr()
                    .cast::<Value>()
                    .copy_from_nonoverlapping(words.as_ptr(), 3)
            };
            let value = Value::from_ptr(source.as_ptr());
            let copy = vm
                .execute_function_with_args(FunctionId(0), &[value])
                .unwrap();
            assert_ne!(copy.to_bits(), value.to_bits());
            assert_eq!(
                source.header().flags.contains(ObjectFlags::HAS_REFS),
                descriptor
            );
            for root in [value, copy] {
                vm.state.user_tls_slots.insert(0, root);
                let mark = vm.state.shadow_mark();
                assert!(mark.is_reachable(root.as_ptr::<u8>().addr()));
                // A descriptor copy has its own backing, while raw bytes
                // that look like the same descriptor must have no child.
                assert_eq!(
                    mark.is_reachable(target),
                    descriptor && root.to_bits() == value.to_bits()
                );
                assert_eq!(mark.reachable_objects.len(), 1 + usize::from(descriptor));
                vm.state.user_tls_slots.remove(&0);
            }
            previous = Some((source.as_ptr().addr(), source.header().generation));
            // SAFETY: no VM roots reference the source. The clone has its own
            // allocation and the backing stays live until the fixture ends.
            unsafe { vm.state.heap.free(source) };
        }
    }
}

#[test]
fn byte_list_wire_clone_owns_the_initialized_prefix_and_spare_capacity() {
    use verum_vbc::{
        FunctionDescriptor, Instruction as I, TypeRef,
        bytecode::encode_instruction,
        deserialize::deserialize_module,
        instruction::MemSubOpcode as M,
        interpreter::{Interpreter, OBJECT_HEADER_SIZE},
        module::ParamDescriptor,
        serialize::serialize_module,
    };

    // A zero-length list still owns its reserved bytes. The 24-byte backing
    // collides with the descriptor size. A 25th push forces replacement.
    for len in [0usize, 1, 24, 25] {
        for typed in [false, true] {
            let mut module = VbcModule::new("packed_copy".into());
            let mut add = |name: &str, ops: &[I]| {
                let mut f = FunctionDescriptor::new(module.strings.intern(name));
                f.id = FunctionId(module.functions.len() as u32);
                f.params.push(ParamDescriptor::default());
                f.register_count = 5;
                f.bytecode_offset = module.bytecode.len() as u32;
                for op in ops {
                    encode_instruction(op, &mut module.bytecode);
                }
                f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
                module.add_function(f);
            };
            let mut ops = verum_common::List::new();
            ops.push(I::MemExtended {
                sub_op: M::NewByteList as u8,
                operands: vec![1, 0],
            });
            ops.push(I::LoadI {
                dst: Reg(2),
                value: 73,
            });
            for _ in 0..len {
                ops.push(I::ListPush {
                    list: Reg(1),
                    val: Reg(2),
                });
            }
            ops.push(I::Ret { value: Reg(1) });
            add("produce", &ops);

            ops.clear();
            ops.push(if typed {
                I::CloneTyped {
                    dst: Reg(1),
                    src: Reg(0),
                    type_ref: TypeRef::Array {
                        element: Box::new(TypeRef::Concrete(TypeId::BYTE)),
                        length: len as u64,
                    },
                }
            } else {
                I::Clone {
                    dst: Reg(1),
                    src: Reg(0),
                }
            });
            ops.push(I::LoadI {
                dst: Reg(2),
                value: 73,
            });
            ops.push(I::LoadI {
                dst: Reg(3),
                value: 99,
            });
            ops.push(I::LoadI {
                dst: Reg(4),
                value: 0,
            });
            if len == 0 {
                ops.push(I::ListPush {
                    list: Reg(0),
                    val: Reg(2),
                });
                ops.push(I::ListPush {
                    list: Reg(1),
                    val: Reg(3),
                });
            } else {
                ops.push(I::SetE {
                    arr: Reg(1),
                    idx: Reg(4),
                    value: Reg(3),
                });
            }
            ops.push(I::Ret { value: Reg(1) });
            add("copy_then_write", &ops);

            let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
            let mut vm = Interpreter::try_new_validated(wire.into()).unwrap();
            let original = vm
                .execute_function_with_args(FunctionId(0), &[Value::from_i64(24)])
                .unwrap();
            vm.state.user_tls_slots.insert(0, original);
            let copied = vm
                .execute_function_with_args(FunctionId(1), &[original])
                .unwrap();
            vm.state.user_tls_slots.insert(1, copied);
            assert_ne!(original.to_bits(), copied.to_bits());
            let capacity = if len > 24 { 48 } else { 24 };
            let check = |state: &InterpreterState, value: Value, expected| {
                let data = value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
                let owner = state.heap.get_object(data).unwrap();
                assert_eq!(owner.type_id(), TypeId::BYTE_LIST);
                assert_eq!(owner.size(), 24);
                // SAFETY: the live 24-byte descriptor contains three initialized slots.
                let [n, cap, backing] = unsafe { data.cast::<[Value; 3]>().read() };
                assert_eq!(n.try_as_i64(), Some(len.max(1) as i64));
                assert_eq!(cap.try_as_i64(), Some(capacity));
                let ptr = backing.as_ptr::<u8>();
                let buf = state
                    .heap
                    .get_object(ptr.wrapping_add(OBJECT_HEADER_SIZE))
                    .unwrap();
                assert_eq!(buf.size(), capacity as u32);
                let bytes = &buf.data_slice()[..len.max(1)];
                assert_eq!(bytes[0], expected, "len={len} typed={typed}");
                assert!(bytes[1..].iter().all(|&b| b == 73));
                (owner, buf)
            };
            let (first, first_buf) = check(&vm.state, original, 73);
            let (second, second_buf) = check(&vm.state, copied, 99);
            assert_ne!(first_buf.as_ptr(), second_buf.as_ptr());
            assert_eq!(audit(&vm.state).reachable_objects.len(), 4);
            let frees = vm.state.heap.stats().total_frees;
            vm.state.user_tls_slots.remove(&0);
            let marked = audit(&vm.state);
            assert_eq!(marked.reachable_objects.len(), 2);
            assert!(marked.is_unreachable(first.as_ptr().addr()));
            assert!(marked.is_unreachable(first_buf.as_ptr().addr()));
            assert!(marked.is_reachable(second.as_ptr().addr()));
            assert!(marked.is_reachable(second_buf.as_ptr().addr()));
            // SAFETY: the first list is no longer lent to the guest. Each
            // descriptor owns its own distinct, initialized byte buffer.
            unsafe {
                vm.state.heap.free(first);
                vm.state.heap.free(first_buf);
            }
            assert_eq!(check(&vm.state, copied, 99).1.as_ptr(), second_buf.as_ptr());
            vm.state.user_tls_slots.remove(&1);
            assert!(audit(&vm.state).reachable_objects.is_empty());
            // SAFETY: the second list is no longer lent to the guest either.
            unsafe {
                vm.state.heap.free(second);
                vm.state.heap.free(second_buf);
            }
            assert_eq!(vm.state.heap.stats().total_frees - frees, 4);
        }
    }
}

#[test]
fn byte_list_clone_refuses_invalid_or_unreadable_storage_before_publication() {
    use verum_vbc::{Instruction as I, interpreter::InterpreterError};

    for clone in [
        I::Clone { dst: Reg(1), src: Reg(0) },
        I::CloneTyped {
            dst: Reg(1),
            src: Reg(0),
            type_ref: verum_vbc::TypeRef::Array {
                element: Box::new(verum_vbc::TypeRef::Concrete(TypeId::BYTE)),
                length: 2,
            },
        },
    ] {
        // The only change between the budget cases is one byte of authorized space.
        for case in [
            "length",
            "extent",
            "short header",
            "wide header",
            "self",
            "descriptor backing",
            "owner denied",
            "data denied",
            "budget",
            "exact",
        ] {
            let mut vm = byte_list_vm(&[clone.clone(), I::Ret { value: Reg(1) }]);
            let fields = match case {
                "short header" => 2,
                "wide header" => 4,
                _ => 3,
            };
            let mut source = vm
                .state
                .heap
                .alloc_array(TypeId::BYTE_LIST, fields)
                .unwrap();
            let mut bytes = if case == "descriptor backing" {
                vm.state.heap.alloc_array(TypeId::BYTE_LIST, 3).unwrap()
            } else {
                vm.state.heap.alloc(TypeId::BYTE_LIST, 2).unwrap()
            };
            let original = Value::from_ptr(source.as_ptr());
            let len = if case == "length" { 3 } else { 2 };
            let cap = if case == "extent" { 3 } else { 2 };
            let backing = if case == "self" {
                original
            } else {
                Value::from_ptr(bytes.as_ptr())
            };
            let words = [Value::from_i64(len), Value::from_i64(cap), backing];
            // SAFETY: both objects are freshly allocated. Initialize at most the
            // available slots even for the deliberately truncated descriptor.
            unsafe {
                source
                    .data_ptr()
                    .cast::<Value>()
                    .copy_from_nonoverlapping(words.as_ptr(), fields.min(3));
                if case == "owner denied" {
                    source.header_mut().capabilities &= !Capabilities::READ;
                }
                if case == "data denied" {
                    bytes.header_mut().capabilities &= !Capabilities::READ;
                }
            }
            if case == "budget" || case == "exact" {
                vm.state.config.typed_copy_limits.max_allocation_bytes =
                    if case == "exact" { 26 } else { 25 };
            }
            let before = vm.state.heap.object_count();
            let result = vm.execute_function_with_args(FunctionId(0), &[original]);
            if case == "exact" {
                assert_ne!(result.unwrap().to_bits(), original.to_bits());
                assert_eq!(vm.state.heap.object_count(), before + 2);
            } else {
                assert!(
                    matches!(result, Err(InterpreterError::InvalidOperand { .. })),
                    "{case}: {result:?}"
                );
                assert_eq!(vm.state.heap.object_count(), before, "{case}");
            }
        }
    }
}

#[test]
fn packed_list_producers_trace_only_the_committed_backing() {
    use verum_vbc::{
        Instruction as I, TypeRef,
        instruction::MemSubOpcode as M,
        interpreter::{OBJECT_HEADER_SIZE, ObjectFlags},
    };

    let mut ops = verum_common::List::new();
    ops.push(I::LoadI {
        dst: Reg(1),
        value: 24,
    });
    ops.push(I::MemExtended {
        sub_op: M::NewByteList as u8,
        operands: vec![2, 1],
    });
    ops.push(I::LoadI {
        dst: Reg(3),
        value: 90,
    });
    for _ in 0..24 {
        ops.push(I::ListPush {
            list: Reg(2),
            val: Reg(3),
        });
    }
    ops.push(I::LoadI {
        dst: Reg(4),
        value: 31,
    });
    let count = ops.len();
    for (op, result, len, cap) in [
        (None, 2, 24, 24),
        (
            Some(I::Clone {
                dst: Reg(5),
                src: Reg(2),
            }),
            5,
            24,
            24,
        ),
        (
            Some(I::CloneTyped {
                dst: Reg(5),
                src: Reg(2),
                type_ref: TypeRef::Array {
                    element: Box::new(TypeRef::Concrete(TypeId::BYTE)),
                    length: 24,
                },
            }),
            5,
            24,
            24,
        ),
        (
            Some(I::MemExtended {
                sub_op: M::ListStorageEmptyLike as u8,
                operands: vec![5, 2],
            }),
            5,
            0,
            24,
        ),
        (
            Some(I::MemExtended {
                sub_op: M::ListStorageResize as u8,
                operands: vec![5, 2, 4],
            }),
            2,
            24,
            31,
        ),
        (
            Some(I::ListPush {
                list: Reg(2),
                val: Reg(3),
            }),
            2,
            25,
            48,
        ),
        (
            Some(I::GetE {
                dst: Reg(5),
                arr: Reg(2),
                idx: Reg(0),
            }),
            5,
            24,
            24,
        ),
    ] {
        ops.truncate(count);
        ops.extend(op);
        ops.push(I::Ret { value: Reg(result) });
        let mut vm = byte_list_vm(&ops);
        let range = vm.state.heap.alloc_array(TypeId::RANGE, 3).unwrap();
        let words = [
            Value::from_i64(0),
            Value::from_i64(24),
            Value::from_bool(false),
        ];
        // SAFETY: the newly allocated range contains exactly three slots.
        unsafe {
            range
                .data_ptr()
                .cast::<Value>()
                .copy_from_nonoverlapping(words.as_ptr(), 3)
        };
        let arg = Value::from_ptr(range.as_ptr());
        let root = vm
            .execute_function_with_args(FunctionId(0), &[arg])
            .unwrap();
        vm.state.user_tls_slots.insert(0, root);
        let mark = vm.state.shadow_mark();
        assert_eq!(mark.reachable_objects.len(), 2);
        assert!(mark.is_reachable(root.as_ptr::<u8>().addr()));
        let data = root.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
        let owner = vm.state.heap.get_object(data).unwrap();
        assert_eq!(owner.type_id(), TypeId::BYTE_LIST);
        assert!(owner.header().flags.contains(ObjectFlags::HAS_REFS));
        assert_eq!(owner.size(), 24);
        // SAFETY: live descriptor of three complete slots established above.
        let [length, capacity, backing] = unsafe { data.cast::<[Value; 3]>().read() };
        assert_eq!(length.try_as_i64(), Some(len));
        assert_eq!(capacity.try_as_i64(), Some(cap));
        assert!(mark.is_reachable(backing.as_ptr::<u8>().addr()));
        let bytes = vm
            .state
            .heap
            .get_object(backing.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
            .unwrap();
        assert_eq!(bytes.type_id(), TypeId::BYTE_LIST);
        assert!(!bytes.header().flags.contains(ObjectFlags::HAS_REFS));
        assert_eq!(bytes.size() as i64, cap);
        assert!(bytes.data_slice()[..len as usize].iter().all(|&b| b == 90));
        vm.state.user_tls_slots.remove(&0);
        assert!(vm.state.shadow_mark().reachable_objects.is_empty());
    }
}

#[test]
fn byte_view_roots_follow_live_payload_ranges_without_scanning_their_bytes() {
    // Eight bytes qualify for exact pages. Nine use standalone storage.
    for n in [8usize, 9] {
        let mut s = new_state();
        let (victim, tagged) = alloc_record(&mut s, &[Value::unit()]);
        let mut data = [0u8; 9];
        data[..8].copy_from_slice(&tagged.to_bits().to_ne_bytes());
        let bytes = &data[..n];
        for (owner, offset) in [
            (s.heap.alloc(TypeId::U8, n).unwrap(), 0),
            // Raw backing from an adopted host Text or a packed list.
            (
                s.heap
                    .alloc_with_init(TypeId::UNIT, n, |p| p.copy_from_slice(bytes))
                    .unwrap(),
                0,
            ),
            (
                s.heap
                    .alloc_with_init(TypeId::BYTE_LIST, n, |p| p.copy_from_slice(bytes))
                    .unwrap(),
                0,
            ),
            (s.heap.alloc_byte_literal(bytes).unwrap(), 16),
            (
                s.heap.alloc_text(bytes).unwrap(),
                verum_vbc::interpreter::TEXT_RECORD_SIZE,
            ),
        ] {
            let base = owner.as_ptr().addr();
            let first = owner.data_ptr().wrapping_add(offset);
            // Never read the presented ranges. Only the descriptors are roots.
            for (ptr, len, reachable) in [
                (first, n as u64, true),
                (first.wrapping_add(1), (n - 1) as u64, true),
                (first.wrapping_add(n - 1), 1, true),
                (first.wrapping_add(1), n as u64, false),
                (first, n as u64 + 1, false),
                (first, u64::MAX, false),
                (first.wrapping_sub(1), 1, false),
                (first.wrapping_add(n), 1, false),
                (first.wrapping_add(n), 0, false),
                (first, 0, false),
            ] {
                let view = s.heap.alloc_byte_slice(ptr, len).unwrap();
                s.user_tls_slots.insert(0, Value::from_ptr(view.as_ptr()));
                let all = s.shadow_mark();
                assert!(all.is_reachable(view.as_ptr().addr()));
                assert_eq!(
                    all.is_reachable(base),
                    reachable,
                    "offset={offset}, n={n}, len={len}"
                );
                assert!(!all.is_reachable(victim));
                assert_eq!(all.reachable_objects.len(), 1 + usize::from(reachable));
            }
            let tail = s.heap.alloc_byte_slice(first.wrapping_add(1), 1).unwrap();
            s.user_tls_slots.insert(0, Value::from_ptr(tail.as_ptr()));
            assert!(s.shadow_mark().is_reachable(base));
            let omitted =
                s.shadow_mark_with(&ShadowMarkFilter::all().without(RootCategory::UserTlsSlots));
            assert!(omitted.is_unreachable(base));
            // SAFETY: no further access to the owner. The remaining descriptor
            // is inspected strictly as a lookup key, never as a byte source.
            unsafe { s.heap.free(owner) };
            let dead = s.shadow_mark();
            assert!(dead.is_reachable(tail.as_ptr().addr()));
            assert_eq!(dead.reachable_objects.len(), 1);
            s.user_tls_slots.remove(&0);
        }
    }
}

#[test]
fn empty_byte_view_at_adjacent_live_header_retains_neither_allocation() {
    let mut s = new_state();
    let left = s.heap.alloc(TypeId::U8, 8).unwrap();
    let right = s.heap.alloc(TypeId::U8, 8).unwrap();
    let end = left.data_ptr().wrapping_add(8);
    assert_eq!(end.addr(), right.as_ptr().addr());
    let view = s.heap.alloc_byte_slice(end, 0).unwrap();
    s.user_tls_slots.insert(0, Value::from_ptr(view.as_ptr()));
    let all = s.shadow_mark();
    assert!(all.is_reachable(view.as_ptr().addr()));
    assert!(all.is_unreachable(left.as_ptr().addr()));
    assert!(all.is_unreachable(right.as_ptr().addr()));
}

#[test]
fn text_roots_trace_exact_buffer_bounds_including_empty_mutable_capacity() {
    let mut s = new_state();
    for (ty, offset, len, cap, reachable) in [
        (TypeId::U8, 1, 7, 0, true),
        (TypeId::U8, 1, 8, 0, false),
        (TypeId::UNIT, 0, 0, 7, true),
        (TypeId::UNIT, 0, 0, 8, false),
        (TypeId::UNIT, 0, 8, 7, false),
    ] {
        let backing = s.heap.alloc(ty, 8).unwrap();
        let data = backing.data_ptr().wrapping_add(offset);
        let fields = [
            Value::from_ptr(data),
            Value::from_i64(len),
            Value::from_i64(cap),
        ];
        let text = s
            .heap
            .alloc_with_init(TypeId::TEXT, 24, |record| {
                for (slot, value) in record.chunks_exact_mut(8).zip(fields) {
                    slot.copy_from_slice(&value.to_bits().to_ne_bytes());
                }
            })
            .unwrap();
        s.user_tls_slots.insert(0, Value::from_ptr(text.as_ptr()));
        let all = s.shadow_mark();
        assert!(all.is_reachable(text.as_ptr().addr()));
        assert_eq!(all.is_reachable(backing.as_ptr().addr()), reachable);
    }
}

#[test]
fn interior_fat_root_uses_its_owner_geometry_and_incarnation() {
    use verum_vbc::interpreter::OBJECT_HEADER_SIZE;
    use verum_vbc::value::FatRef;

    for (ty, width, fmt, n) in [
        (TypeId::U8, 1usize, 1, 8usize),
        (TypeId::U8, 1, 1, 9),
        (TypeId::U16, 2, 2, 4),
        (TypeId::F32, 4, 0x84, 4),
        (TypeId::F64, 8, 0x88, 4),
        (TypeId::ARRAY, 8, 0, 4),
    ] {
        let mut vm = new_state();
        let owner = vm.heap.alloc(ty, n * width).unwrap();
        let addr = owner.as_ptr().addr();
        let data = owner.data_ptr();
        let make = |start: usize, len: u64, generation: u32, epoch: u16, rights: Capabilities| {
            let mut view = FatRef::slice(data.wrapping_add(start), generation, epoch, rights, len);
            view.offset = (OBJECT_HEADER_SIZE + start) as u32;
            view.reserved = fmt;
            view
        };
        let gen_id = owner.generation();
        let epoch = owner.epoch();
        let count = (n - 1) as u64;
        let live = make(width, count, gen_id, epoch, Capabilities::READ_ONLY);
        let mut verify = |view: FatRef, expected| {
            vm.user_tls_slots.insert(0, Value::from_fat_ref(view));
            let mark = vm.shadow_mark();
            assert_eq!(mark.is_reachable(addr), expected, "{ty:?} {view:?}");
            assert_eq!(mark.reachable_objects.len(), usize::from(expected));
        };
        verify(live, true);
        verify(
            make(
                width,
                count,
                gen_id,
                epoch,
                Capabilities::new(Capabilities::WRITE),
            ),
            true,
        );
        verify(
            make(
                width,
                count,
                gen_id.wrapping_add(1),
                epoch,
                Capabilities::READ_ONLY,
            ),
            false,
        );
        verify(
            make(
                width,
                count,
                gen_id,
                epoch.wrapping_add(1),
                Capabilities::READ_ONLY,
            ),
            false,
        );
        verify(
            make(width, count + 1, gen_id, epoch, Capabilities::READ_ONLY),
            false,
        );
        verify(
            make(width, u64::MAX, gen_id, epoch, Capabilities::READ_ONLY),
            false,
        );
        verify(
            FatRef {
                reserved: fmt ^ 1,
                ..live
            },
            false,
        );
        verify(
            FatRef {
                offset: live.offset - 1,
                ..live
            },
            false,
        );
        // No fallback to a raw data pointer when a nonzero offset is invalid.
        let first = make(0, n as u64, gen_id, epoch, Capabilities::READ_ONLY);
        verify(FatRef { offset: 1, ..first }, false);
        verify(FatRef { offset: 0, ..first }, true);
        if width > 1 {
            verify(make(1, 1, gen_id, epoch, Capabilities::READ_ONLY), false);
        }
        verify(live, true);
        assert!(audit(&vm).is_reachable(addr));
        vm.user_tls_slots.remove(&0);
        assert!(audit(&vm).is_unreachable(addr));
        // SAFETY: the only guest slice has been withdrawn by its owner.
        unsafe { vm.heap.free(owner) };
        assert_eq!((vm.heap.object_count(), vm.heap.allocated()), (0, 0));
        let successor = vm.heap.alloc(ty, n * width).unwrap();
        vm.user_tls_slots.insert(0, Value::from_fat_ref(live));
        assert!(vm.shadow_mark().is_unreachable(successor.as_ptr().addr()));
    }
}

#[test]
fn interior_value_slice_as_sole_root_keeps_transitive_children_live() {
    use verum_vbc::interpreter::OBJECT_HEADER_SIZE;
    use verum_vbc::value::FatRef;
    let mut vm = new_state();
    let child = owned_record(&mut vm, &[Value::unit()]);
    let tagged = Value::from_ptr(child.as_ptr());
    let owner = vm
        .heap
        .alloc_with_init(TypeId::ARRAY, 16, |data| {
            data[..8].copy_from_slice(&Value::unit().to_bits().to_ne_bytes());
            data[8..].copy_from_slice(&tagged.to_bits().to_ne_bytes());
        })
        .unwrap();
    let mut tail = FatRef::slice(
        owner.data_ptr().wrapping_add(8),
        owner.generation(),
        owner.epoch(),
        Capabilities::READ_ONLY,
        1,
    );
    tail.offset = (OBJECT_HEADER_SIZE + 8) as u32;
    vm.user_tls_slots.insert(0, Value::from_fat_ref(tail));
    let before = vm.shadow_mark();
    assert!(before.is_reachable(owner.as_ptr().addr()));
    assert!(before.is_reachable(child.as_ptr().addr()));
    assert_eq!(audit(&vm).reachable_objects.len(), 2);
    vm.user_tls_slots.remove(&0);
    let released = audit(&vm);
    assert!(released.is_unreachable(owner.as_ptr().addr()));
    assert!(released.is_unreachable(child.as_ptr().addr()));
    // SAFETY: the only guest slice is gone. Retire the array before the
    // record it references, using the original test allocation handles.
    unsafe {
        vm.heap.free(owner);
        vm.heap.free(child);
    }
    assert_eq!((vm.heap.object_count(), vm.heap.allocated()), (0, 0));
}
