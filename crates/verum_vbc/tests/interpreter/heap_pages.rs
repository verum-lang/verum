//! Heap storage must preserve owner, payload and generation identity.
use super::*;
use verum_common::List;

#[test]
fn object_projection_rechecks_the_allocator_limit_for_new_and_cached_loans() {
    use crate::value::Capabilities;
    let word = size_of::<Value>();
    for size in [word + 1, word * 2] {
        let mut heap = Heap::new();
        let mut owner = heap.alloc(TypeId::U8, size).unwrap();
        let address = owner.as_ptr().addr();
        let cached = heap
            .project_object_field(address, 0, Capabilities::READ_ONLY)
            .unwrap();
        assert!(heap.thin_ref(cached).is_ok());
        let extra = size / word * word;
        assert!(
            heap.project_object_field(address, extra, Capabilities::READ_ONLY)
                .is_err()
        );
        // SAFETY: the fixture mutates the live header only. Tickets are
        // checked without reading any bytes outside the allocation.
        unsafe { owner.header_mut().size = (extra + word) as u32 };
        assert!(
            heap.project_object_field(address, extra, Capabilities::READ_ONLY)
                .is_err()
        );
        assert!(heap.thin_ref(cached).is_err());
        // SAFETY: a shorter logical extent is valid within this allocation.
        unsafe { owner.header_mut().size = word as u32 };
        assert!(heap.thin_ref(cached).is_ok());
        assert!(
            heap.project_object_field(address, word, Capabilities::READ_ONLY)
                .is_err()
        );
        // SAFETY: the fixture owns this allocation. Retire the loan with it.
        unsafe {
            owner.header_mut().size = size as u32;
            heap.free(owner);
        }
        assert!(heap.thin_ref(cached).is_err());
    }
}

#[test]
fn only_exact_live_slots_grant_access_including_empty_payloads() {
    let mut heap = Heap::new();
    let mut foreign = Heap::new();
    for size in [0, 1, 7, 8, 16, 24, 32, 40, 48, 56, 64, 65, 72, 4097] {
        let object = heap.alloc(TypeId::BYTE_LIST, size).unwrap();
        let neighbor = heap.alloc(TypeId::BYTE_LIST, size).unwrap();
        let ptr = object.as_ptr();
        let data = object.data_ptr();
        assert_eq!(ptr.addr() % MIN_ALIGNMENT, 0);
        assert_eq!(data.addr(), ptr.addr() + OBJECT_HEADER_SIZE);
        assert_ne!(data, neighbor.as_ptr().cast());
        assert!(!heap.contains(data.cast()));
        assert!(!heap.contains(ptr.cast::<u8>().wrapping_add(8).cast()));
        assert!(heap.get_object(data.wrapping_add(1)).is_none());
        assert_eq!(heap.get_object(data).unwrap().as_ptr(), ptr);
        assert_eq!(heap.backing_view(data).payload_size, Some(size));
        assert!(!foreign.contains(ptr));
        assert!(foreign.get_object(data).is_none());
        assert!(matches!(
            foreign.validate_reference(&object, object.generation(), object.epoch()),
            Err(InterpreterError::CbgrViolation {
                kind: CbgrViolationKind::UseAfterFree,
                ..
            })
        ));
        // SAFETY: object is the unique live owner, and neither address is dereferenced.
        unsafe { heap.free(object) };
        assert!(!heap.contains(ptr));
        assert!(heap.get_object(data).is_none());
        assert!(heap.contains(neighbor.as_ptr()));
    }
}

#[test]
fn page_reuse_renews_cbgr_identity_flags_and_zeroes_payload() {
    let mut heap = Heap::new();
    let first = heap.alloc_variant(TypeId::MAYBE, 1, 1).unwrap();
    let ptr = first.as_ptr();
    let old = (first.generation(), first.epoch());
    assert!(first.header().flags.contains(ObjectFlags::VARIANT));
    // SAFETY: the sole live allocation is retired once.
    unsafe { heap.free(first) };
    assert!(!heap.contains(ptr));

    let next = heap.alloc(TypeId::U64, 16).unwrap();
    assert_eq!(ptr, next.as_ptr());
    assert!(next.header().flags.is_empty());
    assert_eq!(next.data_slice(), &[0; 16]);
    assert_ne!(next.generation(), old.0);
    assert!(heap.validate_reference(&next, old.0, old.1).is_err());
    heap.validate_reference(&next, next.generation(), next.epoch())
        .unwrap();
    assert_eq!(heap.stats().generation_mismatches, 1);
    assert_eq!(
        heap.stats().total_bytes,
        2 * (OBJECT_HEADER_SIZE + 16) as u64
    );
    assert_eq!(heap.stats().peak_bytes, OBJECT_HEADER_SIZE + 16);
}

#[test]
fn page_retirement_and_relocation_preserve_other_classes() {
    let mut heap = Heap::new();
    let mut live = List::new();
    let mut bytes = 0;
    for i in 0..8192usize {
        let size = [8, 16, 24, 64][i % 4];
        bytes += OBJECT_HEADER_SIZE + size;
        let object = heap
            .alloc_with_init(TypeId::BYTE_LIST, size, |data| {
                data.fill(i as u8);
            })
            .unwrap();
        live.push(Some(object));
    }
    // Exact and partial bitmap tails. Empty pages of several sizes while
    // keeping every other page's stable object addresses observable.
    for index in (0..live.len()).step_by(3).chain(0..4096) {
        if let Some(object) = live[index].take() {
            bytes -= OBJECT_HEADER_SIZE + object.size() as usize;
            // SAFETY: each owner is taken exactly once from the live list.
            unsafe { heap.free(object) };
        }
    }
    assert_eq!(heap.allocated(), bytes);
    for (i, slot) in live.iter().enumerate() {
        if let Some(object) = slot {
            assert!(heap.contains(object.as_ptr()));
            assert!(object.data_slice().iter().all(|&value| value == i as u8));
        }
    }
    for i in 0..8192 {
        let object = heap.alloc(TypeId::U64, [64, 16, 24, 8][i % 4]).unwrap();
        assert!(object.data_slice().iter().all(|&value| value == 0));
    }
    let members: verum_common::Set<_> = heap.objects.iter().collect();
    assert_eq!(members.len(), heap.object_count());
    assert!(members.iter().all(|ptr| heap.contains(ptr.as_ptr())));
    drop(live);
    // SAFETY: no heap references are used after reset, only membership queries.
    unsafe { heap.clear() };
    assert_eq!(heap.object_count(), 0);
    assert_eq!(heap.allocated(), 0);
    assert!(members.iter().all(|ptr| !heap.contains(ptr.as_ptr())));
}

#[test]
fn unwinding_initializer_never_publishes_a_partial_owner() {
    let mut heap = Heap::new();
    for size in [16, 79] {
        let before = heap.object_count();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = heap.alloc_with_init(TypeId::BYTE_LIST, size, |data| {
                data.fill(255);
                panic!("aborted initialization");
            });
        }));
        assert!(result.is_err());
        assert_eq!(heap.object_count(), before);
        assert_eq!(heap.objects.iter().count(), before);
        let object = heap.alloc(TypeId::BYTE_LIST, size).unwrap();
        assert!(object.data_slice().iter().all(|&byte| byte == 0));
    }
}

#[test]
fn reused_slot_does_not_inherit_a_callable_receipt_or_projection() {
    use crate::{FunctionId, value::Capabilities};

    let mut heap = Heap::new();
    let make = |heap: &mut Heap| {
        heap.alloc_with_init(TypeId(0xc000), 8, |data| {
            // SAFETY: an aligned, fresh eight-byte closure prefix with no captures.
            unsafe { write_closure_data_header(data.as_mut_ptr(), 37, 0) };
        })
        .unwrap()
    };
    let first = make(&mut heap);
    let ptr = first.as_ptr();
    heap.record_callable(&first, FunctionId(37), List::new(), List::new(), false);
    assert_eq!(
        heap.monomorphic_call_target(Value::from_ptr(ptr)).unwrap(),
        Some((FunctionId(37), 0))
    );
    let ticket = heap
        .project_object_field(ptr as usize, 0, Capabilities::READ_ONLY)
        .unwrap();
    assert!(heap.thin_ref(ticket).is_ok());
    // SAFETY: no captures or outstanding borrows. Retirement revokes the ticket.
    unsafe { heap.free(first) };
    assert!(heap.thin_ref(ticket).is_err());
    let next = make(&mut heap);
    assert_eq!(next.as_ptr(), ptr);
    let replacement = Value::from_ptr(next.as_ptr());
    assert!(heap.monomorphic_call_target(replacement).is_err());
    let fresh = heap
        .project_object_field(next.as_ptr() as usize, 0, Capabilities::READ_ONLY)
        .unwrap();
    assert_ne!(fresh, ticket);
    assert!(heap.thin_ref(fresh).is_ok());
    assert!(heap.thin_ref(ticket).is_err());
}

#[test]
fn generation_rollover_at_the_same_address_requires_the_allocation_epoch() {
    let mut heap = Heap::new();
    let first = heap.alloc(TypeId::U64, 8).unwrap();
    let ptr = first.as_ptr();
    let (generation, epoch) = (first.generation(), first.epoch());
    // SAFETY: no live references remain, only the captured identity bits.
    unsafe { heap.free(first) };
    heap.generation = verum_common::cbgr::GEN_MAX;
    assert_eq!(heap.next_generation(), verum_common::cbgr::GEN_MAX);
    let second = heap.alloc(TypeId::U64, 8).unwrap();
    assert_eq!(second.as_ptr(), ptr);
    assert_eq!(second.generation(), generation);
    assert_ne!(second.epoch(), epoch);
    assert!(matches!(
        heap.validate_reference(&second, generation, epoch),
        Err(InterpreterError::CbgrViolation {
            kind: CbgrViolationKind::EpochExpired,
            ..
        })
    ));
    assert_eq!(heap.stats().epoch_violations, 1);

    // Advancing the clock does not mutate a live allocation's identity.
    heap.advance_epoch();
    heap.validate_reference(&second, generation, second.epoch())
        .unwrap();
}

#[test]
fn exact_text_fills_the_entire_dirty_slot_and_preserves_the_zeroed_constructor() {
    let mut heap = Heap::new();
    let data = b"a\xff\0bc";
    let dirty = heap
        .alloc_with_init(TypeId::U8, TEXT_RECORD_SIZE + 8, |p| p.fill(0xad))
        .unwrap();
    let old = (dirty.as_ptr(), dirty.generation());
    // SAFETY: the fixture exclusively owns this page slot.
    unsafe { heap.free(dirty) };

    let text = heap.alloc_text_pair(&data[..4], &data[1..]).unwrap();
    assert_eq!(text.as_ptr(), old.0);
    assert_ne!(text.generation(), old.1);
    assert_eq!(text.header().flags, ObjectFlags::TEXT_INLINE);
    let address = text.data_ptr().wrapping_add(TEXT_RECORD_SIZE).cast_const();
    assert_eq!(
        value_as_text_record(&Value::from_ptr(text.as_ptr())),
        Some((address, 8))
    );
    // SAFETY: this live Text has a complete descriptor and eight payload bytes.
    assert_eq!(unsafe { text_record_cap(text.as_ptr().cast()) }, 0);
    assert_eq!(&text.data_slice()[TEXT_RECORD_SIZE..], b"a\xff\0b\xff\0bc");
    // SAFETY: the fixture owns this immutable result exclusively.
    unsafe { heap.free(text) };

    let reserved = heap.alloc_text_with_capacity(b"x", 7).unwrap();
    assert_eq!(reserved.as_ptr(), old.0);
    assert_eq!(
        &reserved.data_slice()[TEXT_RECORD_SIZE..],
        b"x\0\0\0\0\0\0\0"
    );
    let empty = heap.alloc_text_pair(&[], &[]).unwrap();
    assert_eq!(empty.size() as usize, TEXT_RECORD_SIZE);
    assert_eq!(
        value_as_text_record(&Value::from_ptr(empty.as_ptr())),
        Some((empty_byte_slice_ptr().cast_const(), 0))
    );
}

#[test]
fn an_interrupted_payload_writer_never_exposes_a_partial_slot() {
    let mut heap = Heap::new();
    for size in [32, 4097] {
        let charged = (heap.stats().total_allocs, heap.stats().total_bytes);
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // SAFETY: the writer only stores the first byte of this nonempty
            // payload and unconditionally unwinds before returning.
            unsafe {
                let _ = heap.alloc_initialized(TypeId::TEXT, size, false, |dst| {
                    dst.write(0xad);
                    panic!("aborted payload");
                });
            }
        }));
        assert!(failed.is_err());
        assert_eq!(
            (heap.stats().total_allocs, heap.stats().total_bytes),
            charged
        );
        assert_eq!(heap.object_count(), 0);
        assert_eq!(heap.allocated(), 0);
        assert_eq!(heap.objects.iter().count(), 0);
        let next = heap
            .alloc_with_init(TypeId::U8, size, |data| {
                assert!(data.iter().all(|&byte| byte == 0))
            })
            .unwrap();
        // SAFETY: no reference escapes the initializer.
        unsafe { heap.free(next) };
    }
}

#[test]
fn direct_map_result_allocation_precedes_key_retirement_and_replacement() {
    use crate::instruction::{Opcode, Reg};
    use crate::interpreter::InterpreterState;
    use crate::interpreter::dispatch_table::handlers::map_probe::{
        DirectMethodKind, consume_scalar_maybe,
    };
    use crate::jit::runtime_bridge::{
        BRIDGE_DEOPT_AT_PC, BRIDGE_ERROR, BRIDGE_OK, DirectMethodEntry, JitRuntimeContext,
        jit_rt_direct_method,
    };
    use crate::jit::verify::ScalarSlotKind;
    use crate::value::Capabilities;
    use crate::{FunctionId, VbcModule};
    use std::sync::Arc;

    for (insert, hit) in [(false, true), (false, false), (true, true), (true, false)] {
        let mut module = VbcModule::new("map.bridge".into());
        module.header.version_minor = crate::format::MAP_DIRECT_OPS_VERSION;
        let mut state = InterpreterState::new(Arc::new(module));
        state.config.max_instructions = 0;
        state.canonical_map_layout = Some((TypeId::MAP, true));
        state
            .call_stack
            .push_frame(FunctionId(0), 2, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(2);
        let initial = state.heap.allocated();
        let stored = state.heap.alloc_text(b"").unwrap();
        let query = state.heap.alloc_text(if hit { b"" } else { b"x" }).unwrap();
        let key = Value::from_ptr(query.as_ptr());
        let slots = state
            .heap
            .alloc(TypeId::U8, size_of::<[Value; 4]>())
            .unwrap();
        let owner = state
            .heap
            .alloc(TypeId::MAP, size_of::<[Value; 4]>())
            .unwrap();
        let map = Value::from_ptr(owner.as_ptr());
        // Empty Text hashes to zero and Map reserves hash 1 for this case.
        let one = Value::from_i64(1);
        let zero = Value::from_i64(0);
        let old = [
            Value::from_ptr(stored.as_ptr()),
            Value::from_i64(17),
            one,
            zero,
        ];
        // SAFETY: both freshly allocated records contain four aligned words.
        unsafe {
            slots.data_ptr().cast::<[Value; 4]>().write(old);
            owner.data_ptr().cast::<[Value; 4]>().write([
                one,
                one,
                Value::from_ptr(slots.data_ptr()),
                zero,
            ]);
        }
        let loan = state
            .heap
            .project_object_field(
                slots.as_ptr().addr(),
                size_of::<Value>(),
                Capabilities::READ_ONLY,
            )
            .unwrap();
        state.heap.thin_ref(loan).unwrap();
        state.set_reg(Reg(0), map);
        state.set_reg(Reg(1), key);
        let generation = state.registers.get_generation(1);
        let mut regs = [map.to_bits() as i64, key.to_bits() as i64];
        let methods = [DirectMethodEntry {
            kind: if insert {
                DirectMethodKind::MapInsert {
                    map_tid: TypeId::MAP,
                    maybe_tid: TypeId::MAYBE,
                }
            } else {
                DirectMethodKind::MapGet {
                    map_tid: TypeId::MAP,
                    maybe_tid: TypeId::MAYBE,
                }
            },
            fusion: crate::jit::runtime_bridge::DirectMethodFusion::Single,
            val_kind: ScalarSlotKind::Int,
            recv_reg: 0,
            arg0_reg: 1,
            resume_pc: 3,
            call_pc: 17,
            step_count: if insert { 3 } else { 2 },
        }];
        let (a, b) = if insert {
            (regs[1], 23)
        } else {
            (regs[0], regs[1])
        };
        let count = state.heap.object_count();
        for deny in [true, false] {
            let mut ctx = JitRuntimeContext::new(
                &mut state,
                0,
                &[],
                &methods,
                &mut [],
                &[],
                0,
                0,
                false,
                None,
            );
            ctx.regs_ptr = regs.as_mut_ptr();
            ctx.regs_len = regs.len();
            ctx.out_value = -42;
            let bytes = state.heap.allocated();
            if deny {
                // Exercise checked_add without reserving memory or exhausting the host.
                state.heap.allocated = usize::MAX;
            }
            // SAFETY: the frame, method table and both register windows remain live.
            let status = unsafe { jit_rt_direct_method(&mut ctx, 0, a, b) };
            if deny {
                state.heap.allocated = bytes;
            }
            let miss = insert && !hit;
            let committed = !deny && !miss;
            assert_eq!(state.heap.thin_ref(loan).is_ok(), !(committed && insert));
            let mut expected = old;
            if committed && insert {
                expected[1] = Value::from_i64(23);
            }
            // SAFETY: the table is still owned and no direct call can resize it.
            let actual = unsafe { slots.data_ptr().cast::<[Value; 4]>().read() };
            assert_eq!(actual.map(|v| v.to_bits()), expected.map(|v| v.to_bits()));
            assert_eq!(state.get_reg(Reg(0)).to_bits(), map.to_bits());
            assert!(state.heap.contains(stored.as_ptr()));
            if !committed {
                assert_eq!(ctx.out_value, -42);
                assert_eq!(state.heap.object_count(), count);
                assert!(state.heap.contains(query.as_ptr()));
                assert_eq!(state.get_reg(Reg(1)).to_bits(), key.to_bits());
                assert_eq!(state.registers.get_generation(1), generation);
                assert_eq!(regs[1] as u64, key.to_bits());
                if miss {
                    assert_eq!(status, BRIDGE_DEOPT_AT_PC);
                    assert!(ctx.pending_error.is_none());
                } else {
                    assert_eq!(status, BRIDGE_ERROR);
                    assert_eq!(ctx.pending_error_pc, methods[0].call_pc);
                    assert_eq!(ctx.pending_error_opcode, Opcode::CallM as u8);
                    assert!(matches!(
                        ctx.pending_error,
                        Some(InterpreterError::OutOfMemory { .. })
                    ));
                }
            } else {
                assert_eq!(status, BRIDGE_OK);
                assert!(ctx.pending_error.is_none());
                assert!(state.get_reg(Reg(1)).is_unit());
                assert_ne!(state.registers.get_generation(1), generation);
                assert_eq!(regs[1] as u64, Value::unit().to_bits());
                let result = Value::from_bits(ctx.out_value as u64);
                assert_eq!(
                    consume_scalar_maybe(&mut state, result, Some(-1), TypeId::MAYBE, |v| v
                        .try_as_i64()),
                    Some(if hit { 17 } else { -1 })
                );
                assert!(!state.heap.contains(query.as_ptr()));
            }
        }
        // SAFETY: only a declined insert leaves the query owned by the caller.
        // The map, its backing and its original key are still exclusively held.
        unsafe {
            if insert && !hit {
                state.heap.free(query);
            }
            state.heap.free(owner);
            state.heap.free(slots);
            state.heap.free(stored);
        }
        assert_eq!(state.heap.allocated(), initial);
    }
}

#[test]
fn failed_selected_push_keeps_the_original_owner_and_allows_a_fresh_entry() {
    use crate::{
        FunctionDescriptor, Instruction as I, Reg, TypeRef, VbcModule,
        bytecode::encode_instructions_with_fixup,
        instruction::RegRange,
        interpreter::{InterpreterState, execute_table_with_args},
        module::ParamDescriptor,
        value::Capabilities,
    };
    let mut m = VbcModule::new("list.grow".into());
    let mut f = FunctionDescriptor::new(m.intern_string("append"));
    f.id = crate::FunctionId(0);
    f.register_count = 4;
    for ty in [TypeId::LIST, TypeId::TEXT, TypeId::TEXT] {
        f.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    let ops = [
        I::RefLocal {
            dst: Reg(3),
            src: Reg(0),
        },
        I::CallM {
            dst: Reg(2),
            receiver: Reg(3),
            method_id: m.intern_string("push").0,
            args: RegRange::new(Reg(1), 1),
        },
        I::Ret { value: Reg(2) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
    let entry = m.add_function(f);
    m.header.function_table_count = 1;
    let mut s = InterpreterState::new(m.into());

    let stored = s.heap.alloc_text_copy(b"original list element").unwrap();
    let incoming = s.heap.alloc_text_copy(b"transferred exactly once").unwrap();
    let first = Value::from_ptr(stored.as_ptr());
    let old = s
        .heap
        .alloc_array_prefix(TypeId::LIST, 1, 1, first)
        .unwrap();
    let loan = s
        .heap
        .project_object_field(old.as_ptr().addr(), 0, Capabilities::READ_ONLY)
        .unwrap();
    let one = Value::from_i64(1);
    let slots = [one, one, Value::from_ptr(old.as_ptr())];
    let owner = s
        .heap
        .alloc_with_init(TypeId::LIST, size_of::<[Value; 3]>(), |data| {
            for (word, value) in data.chunks_exact_mut(size_of::<Value>()).zip(slots) {
                word.copy_from_slice(&value.to_bits().to_ne_bytes());
            }
        })
        .unwrap();
    let args = [
        Value::from_ptr(owner.as_ptr()),
        Value::from_ptr(incoming.as_ptr()),
        first,
    ];
    let identity = (owner.generation(), owner.epoch());
    let before = s.heap.stats().clone();
    let bytes = s.heap.allocated();
    let requested = OBJECT_HEADER_SIZE + 8 * size_of::<Value>();
    // Fail only the checked Heap charge. CallM has already issued the
    // receiver and arguments. Its destination still contains a live alias.
    s.heap.allocated = usize::MAX;
    let failed = execute_table_with_args(&mut s, entry, &args);
    s.heap.allocated = bytes;
    assert!(
        matches!(failed, Err(InterpreterError::OutOfMemory { requested: n, available: 0 }) if n == requested)
    );
    assert_eq!(s.heap.stats().total_allocs, before.total_allocs);
    assert_eq!(s.heap.stats().total_frees, before.total_frees);
    let read = |object: &Object, i: usize| {
        let word = object
            .data_slice()
            .chunks_exact(size_of::<Value>())
            .nth(i)
            .unwrap();
        Value::from_bits(u64::from_ne_bytes(word.try_into().unwrap()))
    };
    assert!(s.heap.contains(owner.as_ptr()));
    for (i, expected) in slots.into_iter().enumerate() {
        assert_eq!(read(&owner, i).to_bits(), expected.to_bits());
        assert_eq!(s.get_reg(Reg(i as u16)).to_bits(), args[i].to_bits());
    }
    assert!(s.heap.thin_ref(loan).is_ok());
    assert!(s.heap.contains(incoming.as_ptr()));
    assert!(s.heap.contains(stored.as_ptr()));
    assert_eq!(read(&old, 0).to_bits(), first.to_bits());

    // Re-enter without resetting the VM or resuming the failed push.
    let result = execute_table_with_args(&mut s, entry, &args).unwrap();
    assert_eq!(result.to_bits(), Value::unit().to_bits());
    assert_eq!(s.heap.stats().total_allocs - before.total_allocs, 1);
    assert_eq!(s.heap.stats().total_frees, before.total_frees);
    assert_eq!(s.heap.allocated() - bytes, requested);
    assert!(s.heap.contains(owner.as_ptr()));
    assert_eq!((owner.generation(), owner.epoch()), identity);
    assert_eq!(read(&owner, 0).try_as_i64(), Some(2));
    let view = s
        .heap
        .exact_backing(read(&owner, 2).as_ptr::<u8>())
        .unwrap();
    let grown = s.heap.get_object(view.data).unwrap();
    assert_eq!(read(&grown, 0).to_bits(), first.to_bits());
    assert_eq!(read(&grown, 1).to_bits(), args[1].to_bits());
    assert!(s.heap.thin_ref(loan).is_ok());
    assert_eq!(read(&old, 0).to_bits(), first.to_bits());
}
