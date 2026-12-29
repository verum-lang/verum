//! Check conservation of physical bytes and identities across VM lifetimes.
#![cfg(feature = "heap_census")]

use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{CompareOp, RegRange, UnaryIntOp},
    interpreter::{Heap, HeapCensus, InterpreterConfig, InterpreterImage, OBJECT_HEADER_SIZE},
    types::{FieldDescriptor, TypeDescriptor, TypeKind},
};

fn complete(heap: &Heap) -> HeapCensus {
    let report = heap.census();
    assert!(report.complete, "{report:?}");
    assert_eq!((report.dropped, report.mismatches), (0, 0));
    assert_eq!(report.iteration_losses, 0);
    assert_eq!(
        report.iteration_runs.iter().map(|(_, n)| *n).sum::<u64>(),
        report.iteration_batches
    );
    let exits = report.iteration_early_exits;
    assert!(exits.terminal_committed <= exits.producer_branch);
    assert_eq!(
        report
            .iteration_runs
            .iter()
            .map(|(run, n)| u64::from(run.projected_turns) * n)
            .sum::<u64>() + exits.terminal_committed,
        report.elided_method_frames
    );
    assert_eq!(report.live_objects, heap.object_count());
    assert_eq!(report.live_bytes, heap.allocated());
    assert_eq!(report.tracked_objects, report.live_objects);
    assert_eq!(report.tracked_bytes, report.live_bytes);
    assert_eq!(
        report
            .traffic
            .iter()
            .map(|r| r.objects - r.retired_objects)
            .sum::<u64>(),
        report.live_objects as u64
    );
    assert_eq!(
        report
            .traffic
            .iter()
            .map(|r| r.bytes - r.retired_bytes)
            .sum::<u64>(),
        report.live_bytes as u64
    );
    assert_eq!(
        report.rows.iter().map(|r| r.objects).sum::<usize>(),
        report.live_objects
    );
    assert_eq!(
        report.rows.iter().map(|r| r.bytes).sum::<usize>(),
        report.live_bytes
    );
    assert!(
        report
            .rows
            .iter()
            .all(|r| r.bytes == r.object_bytes * r.objects)
    );
    report
}

#[test]
fn a_large_uniform_population_reports_one_group_and_obeys_the_exact_limit() {
    const LIVE: usize = 262_145;
    let mut heap = Heap::new();
    assert!(heap.set_census_limit(2_300_000));
    assert!(heap.set_census_limit(LIVE));
    let allocate = |h: &mut Heap| h.alloc(TypeId::INT, 8).unwrap();
    for _ in 0..LIVE {
        allocate(&mut heap);
    }
    let before = complete(&heap);
    assert_eq!(before.rows.len(), 1);
    assert_eq!(before.rows[0].objects, LIVE);
    assert_eq!(before.traffic.len(), 1);
    let extra = allocate(&mut heap);
    let partial = heap.census();
    assert!(!partial.complete);
    assert_eq!(partial.live_objects, LIVE + 1);
    assert_eq!(partial.tracked_objects, LIVE);
    assert_eq!((partial.dropped, partial.mismatches), (1, 0));
    assert_eq!(partial.rows, before.rows);
    // SAFETY: extra is unique and no handles to the other objects were saved.
    unsafe {
        heap.free(extra);
        heap.clear();
    }
    assert!(complete(&heap).traffic.is_empty());
    assert!(heap.set_census_limit(1));
    allocate(&mut heap);
    assert_eq!(complete(&heap).tracked_objects, 1);
}

#[test]
fn moving_page_metadata_keeps_the_surviving_site_and_standalone_owners() {
    let mut heap = Heap::new();
    // A full first page and one live slot of the next. Emptying the first
    // relocates the second page's metadata into the first directory position.
    let mut first = List::new();
    for _ in 0..(16 * 1024 / (OBJECT_HEADER_SIZE + 8)) {
        first.push(heap.alloc(TypeId::INT, 8).unwrap());
    }
    let survivor = heap.alloc(TypeId::FLOAT, 8).unwrap();
    let odd = heap.alloc(TypeId::U8, 3).unwrap();
    let large = heap.alloc(TypeId::U8, 80).unwrap();
    let before = complete(&heap);
    for obj in first {
        // SAFETY: these independent objects have no other owners.
        unsafe { heap.free(obj) };
    }
    // SAFETY: the first standalone allocation is unique.
    unsafe { heap.free(odd) };
    let after = complete(&heap);
    assert_eq!(after.live_objects, 2);
    assert_eq!(after.live_bytes, OBJECT_HEADER_SIZE * 2 + 88);
    assert_eq!(after.rows.len(), 2);
    assert!(after.rows.iter().all(|r| before.rows.contains(r)));
    // SAFETY: both remaining objects are uniquely owned.
    unsafe {
        heap.free(survivor);
        heap.free(large);
    }
    assert!(complete(&heap).rows.is_empty());
}

#[test]
fn stale_generation_epoch_or_payload_size_is_excluded_from_live_groups() {
    for size in [8, 75] {
        let mut heap = Heap::new();
        let mut obj = heap.alloc(TypeId::U8, size).unwrap();
        let original = *obj.header();
        for field in 0..3 {
            // SAFETY: the allocation is live and exclusive. Only the census
            // reads its header until restoration. No references exist, the
            // payload is plain bytes and the declared length only shrinks.
            let header = unsafe { obj.header_mut() };
            match field {
                0 => header.generation += 1,
                1 => header.epoch += 1,
                _ => header.size -= 1,
            }
            let stale = heap.census();
            assert!(!stale.complete);
            assert_eq!((stale.mismatches, stale.dropped), (1, 0));
            assert_eq!((stale.tracked_objects, stale.tracked_bytes), (0, 0));
            assert!(stale.rows.is_empty());
            // SAFETY: no header borrow remains and the object is still unique.
            unsafe { *obj.header_mut() = original };
            assert_eq!(complete(&heap).tracked_objects, 1);
        }
    }
}

#[test]
fn cumulative_traffic_keeps_retired_producers_and_aggregates_different_sizes() {
    let mut heap = Heap::new();
    for size in [0, 8, 16] {
        let object = heap.alloc(TypeId::UNIT, size).unwrap();
        // SAFETY: the newly allocated object has no observers.
        unsafe { heap.free(object) };
    }
    let report = complete(&heap);
    assert!(report.rows.is_empty());
    assert_eq!(report.traffic.len(), 1);
    let producer = &report.traffic[0];
    assert_eq!((producer.objects, producer.retired_objects), (3, 3));
    assert_eq!(producer.bytes, (3 * OBJECT_HEADER_SIZE + 24) as u64);
    assert_eq!(producer.retired_bytes, producer.bytes);
    assert_eq!(producer.file, "heap_census.rs");
    // SAFETY: all objects have already been retired.
    unsafe { heap.clear() };
    assert!(complete(&heap).traffic.is_empty());
    heap.alloc(TypeId::INT, 8).unwrap();
    assert_eq!(complete(&heap).traffic[0].objects, 1);
}

#[test]
fn exhausting_the_producer_budget_keeps_old_sites_and_marks_traffic_partial() {
    let mut heap = Heap::new();
    assert!(heap.set_census_limit(1));
    for ty in [TypeId::INT, TypeId::FLOAT, TypeId::INT] {
        let object = heap.alloc(ty, 8).unwrap();
        // SAFETY: this is the only owner of the fresh allocation.
        unsafe { heap.free(object) };
    }
    let report = heap.census();
    assert!(!report.complete);
    assert_eq!((report.dropped, report.mismatches), (1, 0));
    assert_eq!(report.traffic.len(), 1);
    assert_eq!(report.traffic[0].objects, 2);
    assert_eq!(report.traffic[0].retired_objects, 2);
    assert_eq!(heap.stats().total_allocs, 3);
    assert_eq!(heap.stats().total_frees, 3);
}

#[test]
fn census_budget_never_limits_guest_allocations_and_clear_starts_a_new_interval() {
    let mut heap = Heap::new();
    assert!(!heap.set_census_limit(usize::MAX));
    assert!(heap.set_census_limit(1));
    for _ in 0..2 {
        let first = heap.alloc(TypeId::INT, 8).unwrap();
        assert!(!heap.set_census_limit(2));
        let other = heap.alloc(TypeId::FLOAT, 8).unwrap();
        let report = heap.census();
        assert!(!report.complete);
        assert_eq!((report.dropped, report.mismatches), (1, 0));
        assert_eq!((report.tracked_objects, report.live_objects), (1, 2));
        assert_eq!(report.rows[0].type_id, TypeId::INT);
        assert_eq!(report.tracked_bytes, OBJECT_HEADER_SIZE + 8);
        // SAFETY: neither fresh object has escaped, both are retired once.
        unsafe {
            heap.free(other);
            heap.free(first);
        }
        let retired = heap.census();
        assert!(!retired.complete);
        assert_eq!(
            (retired.live_objects, retired.dropped, retired.mismatches),
            (0, 1, 0)
        );
        // SAFETY: no outstanding allocation or external reference.
        unsafe { heap.clear() };
        assert!(complete(&heap).rows.is_empty());
    }
}

#[test]
fn registered_shapes_count_paged_and_standalone_payloads_even_with_missing_origins() {
    let mut heap = Heap::new();
    assert!(heap.set_census_limit(1));
    assert!(heap.registered_shapes().unwrap().is_empty());
    let first = heap.alloc(TypeId::INT, 8).unwrap();
    let second = heap.alloc(TypeId::INT, 8).unwrap();
    let empty = heap.alloc(TypeId::UNIT, 0).unwrap();
    let odd = heap.alloc(TypeId::U8, 3).unwrap();
    let large = heap.alloc(TypeId::U8, 72).unwrap();
    let report = heap.census();
    assert!(!report.complete);
    assert_eq!((report.tracked_objects, report.dropped), (1, 4));
    let rows = heap.registered_shapes().unwrap();
    assert_eq!(
        rows.as_slice(),
        &[
            (TypeId::UNIT.0, 0, 1),
            (TypeId::INT.0, 8, 2),
            (TypeId::U8.0, 3, 1),
            (TypeId::U8.0, 72, 1),
        ]
    );
    assert_eq!(heap.allocated(), 5 * OBJECT_HEADER_SIZE + 91);
    let slot = first.as_ptr().addr();
    // SAFETY: the first slot and both standalone objects are uniquely owned.
    unsafe {
        heap.free(first);
        heap.free(odd);
        heap.free(large);
    }
    let replacement = heap.alloc(TypeId::FLOAT, 8).unwrap();
    assert_eq!(replacement.as_ptr().addr(), slot);
    assert_eq!(
        heap.registered_shapes().unwrap().as_slice(),
        &[
            (TypeId::UNIT.0, 0, 1),
            (TypeId::INT.0, 8, 1),
            (TypeId::FLOAT.0, 8, 1),
        ]
    );
    assert_eq!(heap.allocated(), 3 * OBJECT_HEADER_SIZE + 16);
    // SAFETY: there are no outstanding references to these three objects.
    unsafe {
        heap.free(empty);
        heap.free(second);
        heap.free(replacement);
    }
    assert!(heap.registered_shapes().unwrap().is_empty());
    assert!(!heap.census().complete);
}

#[test]
fn shape_limit_counts_distinct_groups_and_refuses_partial_snapshots() {
    const LIMIT: u32 = 16_384;
    let mut heap = Heap::new();
    assert!(heap.set_census_limit(0));
    let owner = |n: u32| TypeId(65_536 + n);
    for i in 0..LIMIT {
        heap.alloc(owner(i), 0).unwrap();
    }
    heap.alloc(owner(0), 0).unwrap();
    let rows = heap.registered_shapes().unwrap();
    assert_eq!(rows.len(), LIMIT as usize);
    assert_eq!(rows[0], (owner(0).0, 0, 2));
    let extra = heap.alloc(owner(LIMIT), 0).unwrap();
    assert_eq!(
        heap.registered_shapes().unwrap_err(),
        "heap shape group budget exceeded"
    );
    assert_eq!(heap.object_count(), LIMIT as usize + 2);
    // SAFETY: the extra registration has not been shared.
    unsafe { heap.free(extra) };
    assert_eq!(heap.registered_shapes().unwrap(), rows);
}

#[test]
fn address_reuse_replaces_the_old_site_and_generation() {
    let mut heap = Heap::new();
    let allocate = |heap: &mut Heap| heap.alloc(TypeId::INT, 8).unwrap();
    let first = allocate(&mut heap);
    let _keep_page_live = allocate(&mut heap);
    let before = complete(&heap);
    assert_eq!(before.rows.len(), 1);
    let row = &before.rows[0];
    assert_eq!(row.file, "heap_census.rs");
    assert_eq!(row.objects, 2);
    assert_eq!((row.origin, row.reissued), (None, None));
    let slot = first.as_ptr().addr();
    let generation = first.generation();
    // SAFETY: the object is uniquely owned and no pointer is dereferenced after retirement.
    unsafe { heap.free(first) };
    let replacement = heap.alloc(TypeId::FLOAT, 8).unwrap();
    assert_eq!(replacement.as_ptr().addr(), slot);
    assert_ne!(replacement.generation(), generation);
    let after = complete(&heap);
    assert_eq!(after.live_bytes, before.live_bytes);
    let prior = after
        .traffic
        .iter()
        .find(|row| row.type_id == TypeId::INT)
        .unwrap();
    assert_eq!((prior.objects, prior.retired_objects), (2, 1));
    assert_eq!(after.rows.len(), 2);
    assert!(
        after
            .rows
            .iter()
            .any(|r| r.type_id == TypeId::FLOAT && r.line != row.line)
    );
    assert!(
        after
            .rows
            .iter()
            .any(|r| r.type_id == TypeId::INT && r.line == row.line)
    );
}

#[test]
fn field_transfer_preserves_initial_sites_and_records_the_new_owner() {
    const PACKET: TypeId = TypeId(TypeId::FIRST_USER);
    const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
    let array = TypeRef::Array {
        element: Box::new(INT),
        length: 17,
    };
    let mut module = VbcModule::new("census".into());
    let mut packet = TypeDescriptor {
        id: PACKET,
        name: module.intern_string("Packet"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    packet.fields.push(FieldDescriptor {
        name: module.intern_string("values"),
        type_ref: array.clone(),
        declaration_type: Some(array.clone()),
        ..Default::default()
    });
    module.types.push(packet);
    module.header.type_table_count = module.types.len() as u32;
    for (name, code) in [
        (
            "entry",
            &[
                I::Call {
                    dst: Reg(0),
                    func_id: 1,
                    args: RegRange::default(),
                },
                I::Ret { value: Reg(0) },
            ][..],
        ),
        // Grow past the original capacity, then move both private allocations
        // into a record that escapes. The replaced buffer must be absent.
        (
            "fresh",
            &[
                I::LoadI {
                    dst: Reg(0),
                    value: 17,
                },
                I::NewList {
                    dst: Reg(1),
                    capacity_hint: 0,
                },
                I::LoadI {
                    dst: Reg(4),
                    value: 73,
                },
                I::Mov {
                    dst: Reg(2),
                    src: Reg(4),
                },
                I::LoadI {
                    dst: Reg(3),
                    value: 0,
                },
                I::CmpI {
                    op: CompareOp::Lt,
                    dst: Reg(4),
                    a: Reg(3),
                    b: Reg(0),
                },
                I::JmpNot {
                    cond: Reg(4),
                    offset: 5,
                },
                I::CloneTyped {
                    dst: Reg(4),
                    src: Reg(2),
                    type_ref: INT,
                },
                I::ListPush {
                    list: Reg(1),
                    val: Reg(4),
                },
                I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: Reg(3),
                    src: Reg(3),
                },
                I::Jmp { offset: -5 },
                I::Mov {
                    dst: Reg(5),
                    src: Reg(1),
                },
                I::New {
                    dst: Reg(3),
                    type_id: PACKET.0,
                    field_count: 1,
                },
                I::CloneTyped {
                    dst: Reg(4),
                    src: Reg(5),
                    type_ref: array.clone(),
                },
                I::SetF {
                    obj: Reg(3),
                    field_idx: 0,
                    value: Reg(4),
                },
                I::Mov {
                    dst: Reg(4),
                    src: Reg(3),
                },
                I::DropTyped {
                    src: Reg(5),
                    type_ref: array,
                },
                I::Ret { value: Reg(4) },
            ][..],
        ),
    ] {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = FunctionId(module.functions.len() as u32);
        f.register_count = 6;
        f.return_type = TypeRef::Concrete(PACKET);
        f.bytecode_offset = module.bytecode.len() as u32;
        encode_instructions_with_fixup(code, &mut module.bytecode);
        f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
        module.add_function(f);
    }
    module.header.function_table_count = 2;
    let mut vm = InterpreterImage::from_linked(module.into())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.execute_function(FunctionId(0)).unwrap();
    let report = complete(&vm.state.heap);
    assert_eq!((report.live_objects, report.reissues), (3, 2), "{report:?}");
    assert_eq!(vm.state.heap.stats().elided_allocs, 2);
    let stats = vm.state.heap.stats();
    assert_eq!(
        report.traffic.iter().map(|r| r.objects).sum::<u64>(),
        stats.total_allocs - stats.elided_allocs
    );
    assert_eq!(
        report.traffic.iter().map(|r| r.bytes).sum::<u64>(),
        stats.total_bytes - stats.elided_bytes
    );
    let wire = &vm.module().bytecode;
    let mut resume = 0;
    assert!(matches!(
        decode_instruction(wire, &mut resume).unwrap(),
        I::Call { .. }
    ));
    let body = &wire[vm.module().functions[1].bytecode_offset as usize..];
    let at = |pc: u32| decode_instruction(body, &mut (pc as usize)).unwrap();
    let mut sites = [false; 3];
    for row in &report.rows {
        let origin = row.origin.unwrap();
        assert_eq!(origin.function_id, FunctionId(1));
        assert_eq!(origin.caller, Some(FunctionId(0)));
        assert_eq!(origin.return_pc, Some(resume as u32));
        match at(origin.pc) {
            I::NewList { .. } => sites[0] = true,
            I::ListPush { .. } => sites[1] = true,
            I::New { .. } => sites[2] = true,
            other => panic!("unexpected origin {other:?}"),
        }
        if row.type_id == TypeId::LIST {
            let transfer = row.reissued.unwrap();
            assert_eq!(transfer.function_id, origin.function_id);
            assert!(matches!(at(transfer.pc), I::New { .. }));
        } else {
            assert_eq!(row.type_id, PACKET);
            assert_eq!(row.reissued, None);
        }
    }
    assert_eq!(sites, [true; 3]);
    vm.state.heap.alloc(TypeId::UNIT, 0).unwrap();
    assert!(
        complete(&vm.state.heap)
            .rows
            .iter()
            .any(|r| r.type_id == TypeId::UNIT && r.origin.is_none())
    );
    vm.reset();
    let reset = complete(&vm.state.heap);
    assert!(reset.rows.is_empty());
    assert!(reset.traffic.is_empty());
    assert_eq!(reset.reissues, 0);
}
