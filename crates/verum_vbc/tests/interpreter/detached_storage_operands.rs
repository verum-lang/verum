use super::storage_operands;

#[test]
fn a_cold_edge_bypassing_try_end_blocks_the_last_buffer_proof() {
    use super::{DetachedSlots, FunctionId, I, Reg, RegRange, VbcModule, decode_instruction};
    use crate::{
        TypeId, TypeRef, bytecode::encode_instructions_with_fixup,
        deserialize::deserialize_module_validated, module::FunctionDescriptor,
        serialize::serialize_module,
    };

    // Both branches reach NewList with exactly one handler installed. The
    // cold edge alone can preserve the cleanup for the previous owner of r0.
    for bypass in [false, true] {
        let mut m = VbcModule::new("reader_scope".into());
        let mut f = FunctionDescriptor::new(m.intern_string("run"));
        f.has_source_body = true;
        f.register_count = 8;
        f.id = FunctionId(0);
        let push = m.intern_string("push").0;
        let read = m.intern_string("probe").0;
        let args = RegRange::new(Reg(3), 1);
        let int = TypeRef::Concrete(TypeId::INT);
        let ops = [
            I::LoadI {
                dst: Reg(0),
                value: 42,
            },
            I::LoadFalse { dst: Reg(7) },
            I::TryBegin { handler_offset: 5 },
            I::JmpIf {
                cond: Reg(7),
                offset: if bypass { 3 } else { 1 },
            },
            I::TryEnd,
            I::TryBegin { handler_offset: 4 },
            I::Jmp { offset: 4 },
            I::DropTyped {
                src: Reg(0),
                type_ref: int.clone(),
            },
            I::RethrowException,
            I::RethrowException,
            I::NewList {
                dst: Reg(0),
                capacity_hint: 4,
            },
            I::Mov {
                dst: Reg(1),
                src: Reg(0),
            },
            I::LoadI {
                dst: Reg(3),
                value: 7,
            },
            I::RefLocal {
                dst: Reg(2),
                src: Reg(1),
            },
            I::CallM {
                dst: Reg(4),
                receiver: Reg(2),
                method_id: push,
                args,
            },
            I::LoadUnit { dst: Reg(2) },
            I::CallM {
                dst: Reg(5),
                receiver: Reg(1),
                method_id: read,
                args,
            },
            I::DropTyped {
                src: Reg(1),
                type_ref: TypeRef::Instantiated {
                    base: TypeId::LIST,
                    args: vec![int],
                },
            },
            I::TryEnd,
            I::RetV,
        ];
        f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
        m.add_function(f);
        m.header.function_table_count = 1;
        let m = deserialize_module_validated(&serialize_module(&m).unwrap()).unwrap();
        let mut pc = 0;
        let mut calls = [0u32; 2];
        let mut n = 0;
        while pc < m.bytecode.len() {
            if matches!(
                decode_instruction(&m.bytecode, &mut pc).unwrap(),
                I::CallM { .. }
            ) {
                calls[n] = pc as u32;
                n += 1;
            }
        }
        assert_eq!(n, 2);
        let result = DetachedSlots::after_append(
            &m,
            FunctionId(0),
            calls[0],
            calls[1],
            Reg(0),
            Reg(1),
            0b111,
            Some(args),
        );
        assert_eq!(result.is_some(), !bypass, "bypass={bypass}");
    }
}

#[test]
fn direct_append_drop_requires_all_paths_and_a_closed_tail() {
    use super::{DetachedSlots, FunctionId, I, Reg, RegRange, VbcModule, decode_instruction};
    use crate::{
        TypeId, TypeRef, bytecode::encode_instructions_with_fixup,
        deserialize::deserialize_module_validated, module::FunctionDescriptor,
        serialize::serialize_module,
    };

    let clear = I::LoadUnit { dst: Reg(2) };
    let copy = |src| I::Mov { dst: Reg(5), src: Reg(src) };
    for (cold, tail, allowed) in [
        (clear.clone(), I::Nop, true),
        (I::Nop, I::Nop, false),            // One edge leaves a live loan.
        (copy(1), I::Nop, false),           // One edge copied the binding.
        (copy(2), I::Nop, false),           // One edge copied the loan.
        (clear.clone(), copy(0), false),    // Constructor read after drop.
    ] {
        let mut m = VbcModule::new("direct_drop".into());
        let mut f = FunctionDescriptor::new(m.intern_string("run"));
        f.has_source_body = true;
        f.register_count = 6;
        f.id = FunctionId(0);
        let ops = [
            I::LoadFalse { dst: Reg(4) },
            I::NewList { dst: Reg(0), capacity_hint: 4 },
            I::Mov { dst: Reg(1), src: Reg(0) },
            I::LoadI { dst: Reg(3), value: 7 },
            I::RefLocal { dst: Reg(2), src: Reg(1) },
            I::CallM {
                dst: Reg(5),
                receiver: Reg(2),
                method_id: m.intern_string("push").0,
                args: RegRange::new(Reg(3), 1),
            },
            I::JmpIf { cond: Reg(4), offset: 2 },
            clear.clone(),
            I::Jmp { offset: 1 },
            cold,
            I::Len { dst: Reg(3), arr: Reg(1), type_hint: 1 },
            I::DropTyped {
                src: Reg(1),
                type_ref: TypeRef::Instantiated {
                    base: TypeId::LIST,
                    args: vec![TypeRef::Concrete(TypeId::INT)],
                },
            },
            tail,
            I::RetV,
        ];
        f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
        m.add_function(f);
        m.header.function_table_count = 1;
        let m = deserialize_module_validated(&serialize_module(&m).unwrap()).unwrap();
        let (mut pc, mut last, mut drop_pc) = (0, 0, 0);
        while pc < m.bytecode.len() {
            match decode_instruction(&m.bytecode, &mut pc).unwrap() {
                I::CallM { .. } => last = pc as u32,
                I::DropTyped { .. } => drop_pc = pc as u32,
                _ => {}
            }
        }
        let proof = DetachedSlots::after_append(
            &m, FunctionId(0), last, drop_pc, Reg(0), Reg(1), 0b111, None,
        );
        assert_eq!(proof.map(|(_, pc)| pc), allowed.then_some(drop_pc), "{ops:?}");
    }
}

#[test]
fn sealed_reader_group_must_be_disjoint_from_every_live_entry() {
    use super::{
        Allocation, Detach, DetachedSlots, FunctionId, Grant, Pending, Phase, ReaderSlots, Reg, Value,
    };

    let caller = FunctionId(27);
    let entry = |output: u16| {
        let reg = Reg(output);
        // Protect both the returned slot and an additional copy.
        let mut slots = DetachedSlots::from_table(3u64 << output, reg).unwrap();
        slots.requires_entry = true;
        let allocation = |extra: usize| Allocation {
            address: usize::from(output) * 128 + extra,
            generation: 1,
            epoch: 1,
            kind: crate::TypeId::LIST,
        };
        Grant {
            depth: 1,
            base: 0,
            caller,
            output: reg,
            generation: (1, 1),
            slots,
            owner: allocation(8),
            buffer: allocation(16),
            capacity: 1,
            count: 1,
            pointer: Value::nil(),
            exports: None,
            phase: Phase::Caller,
            pending: Pending::None,
            loan: None,
            publication: None,
            split_drop: None,
        }
    };
    let mut ledger = Detach::default();
    let writes = [(Reg(1), 0), (Reg(8), 1), (Reg(70), 2)];
    let linked = ReaderSlots::link(Reg(0), &writes);
    let accepts = |ledger: &Detach| {
        ledger.permits_group_slots(caller, Reg(0), &linked, 71, |_| true)
    };
    assert!(!accepts(&ledger));
    ledger.reserve(entry(3)).unwrap();
    ledger.reserve(entry(10)).unwrap();
    assert!(accepts(&ledger));
    assert!(!ledger.permits_group_slots(caller, Reg(0), &linked, 71, |g| g.output != Reg(10)));
    assert!(!ledger.permits_group_slots(caller, Reg(0), &linked, 70, |_| true));
    assert!(!ledger.permits_group_slots(caller, Reg(1), &linked, 71, |_| true));
    let overlap = ReaderSlots::link(Reg(8), &writes);
    assert!(!ledger.permits_group_slots(caller, Reg(8), &overlap, 71, |_| true));
    for slot in [3, 4, 10, 11] {
        let read = ReaderSlots::link(Reg(slot), &writes);
        assert!(!ledger.permits_group_slots(caller, Reg(slot), &read, 71, |_| true));
        let mut conflict = writes;
        conflict[1].0 = Reg(slot);
        let write = ReaderSlots::link(Reg(0), &conflict);
        assert!(!ledger.permits_group_slots(caller, Reg(0), &write, 71, |_| true));
    }
    for changed in [
        Grant { caller: FunctionId(28), ..entry(10) },
        Grant { base: 1, ..entry(10) },
        Grant { phase: Phase::Suspended, ..entry(10) },
        Grant { publication: Some(37), ..entry(10) },
        Grant { exports: Some(4), ..entry(10) },
    ] {
        ledger.entries[1] = changed;
        assert!(!accepts(&ledger));
    }
    ledger.entries[1] = entry(10);
    ledger.grant = Some(entry(15));
    assert!(!accepts(&ledger));
    ledger.grant = None;
    ledger.begin_direct(1, true);
    assert!(!accepts(&ledger));
    assert!(ledger.entries.iter().all(|g| g.pending == Pending::Direct));
    assert!(ledger.departing(1));
}

#[test]
fn linked_reader_slots_preserve_physical_indices_and_reject_truncation() {
    use super::{DetachedSlots, ReaderSlots, Reg};

    let raw = [
        (Reg(63), 1),
        (Reg(64), 0),
        (Reg(127), 2),
        (Reg(64), 3),
        (Reg(255), 1),
        (Reg(1023), 0),
    ];
    let set = ReaderSlots::link(Reg(128), &raw);
    let words = set.words_for(Reg(128), 1024).unwrap();
    for slot in 0..1024u16 {
        let expected = slot == 128 || raw.iter().any(|&(reg, _)| reg == Reg(slot));
        let word = words[usize::from(slot / 64)];
        assert_eq!(word & (1u64 << (slot % 64)) != 0, expected);
    }
    assert!(set.words_for(Reg(128), 1023).is_none());
    assert!(set.words_for(Reg(129), 1024).is_none());
    let owner = DetachedSlots::from_table(1, Reg(0)).unwrap();
    assert!(!owner.intersects_prefix(words));
    assert!(owner.intersects_prefix(&[0; 17]));
    for bad in [Reg(1024), Reg(Reg::MAX)] {
        let extra = [(bad, 0)];
        let too_high = ReaderSlots::link(Reg(1), raw.iter().chain(&extra));
        assert!(too_high.words_for(Reg(1), u16::MAX).is_none());
        let receiver = ReaderSlots::link(bad, &raw);
        assert!(receiver.words_for(bad, u16::MAX).is_none());
    }
    let empty = ReaderSlots::link(Reg(0), &[]);
    assert!(empty.words_for(Reg(0), 1).is_none());
}

// Use real allocations and generations. Only the static owner-slot proof
// is supplied by this fixture. No destructor or release is requested.
impl super::InterpreterState {
    pub(crate) fn with_sealed_test_list(
        &mut self,
        output: super::Reg,
        run: impl FnOnce(&mut Self),
    ) {
        use super::{Allocation, DetachedSlots, LastBuffer, Value, slot_generation};
        use crate::TypeId;
        let caller = self.call_stack.current().unwrap().function;
        let backing = self.heap.alloc_array(TypeId::LIST, 1).unwrap();
        let fields = [
            Value::from_i64(0),
            Value::from_i64(1),
            Value::from_ptr(backing.as_ptr()),
        ];
        let head = self
            .heap
            .alloc_with_init(TypeId::LIST, size_of_val(&fields), |bytes| {
                for (slot, value) in bytes.chunks_exact_mut(8).zip(fields) {
                    slot.copy_from_slice(&value.bits().to_ne_bytes());
                }
            })
            .unwrap();
        let value = Value::from_ptr(head.as_ptr());
        self.set_reg(output, value);
        let generation = slot_generation(self, 0, output).unwrap();
        let mut slots = DetachedSlots::from_table(1u64 << output.0, output).unwrap();
        slots.requires_entry = true;
        let grant = LastBuffer {
            caller,
            output,
            generation,
            slots,
            owner: Allocation::issued(&head),
            buffer: Allocation::issued(&backing),
            capacity: 1,
            count: 0,
            exports: None,
        }
        .transfer(self, value)
        .unwrap();
        let locals = &mut self.transient.local_lists;
        locals.closed = Some(caller);
        locals.detach.reserve(grant).unwrap();
        assert!(!locals.permits_direct_return(1, None));
        run(self);
        assert_eq!(self.get_reg(output).bits(), value.bits());
        assert_eq!(slot_generation(self, 0, output), Some(generation));
        let [entry] = self.transient.local_lists.detach.entries.as_slice() else {
            panic!("expected the sealed entry to survive")
        };
        assert!(entry.checked_buffer(self, value, 0).is_some());
    }
}

#[test]
fn a_checked_buffer_is_exact_and_cannot_outlive_its_inspection() {
    use super::{FunctionId, InterpreterState, Reg, VbcModule};

    let mut state = InterpreterState::new(VbcModule::new("sealed".into()).into());
    let output = Reg(0);
    state.call_stack.push_frame(FunctionId(0), 1, 0, output).unwrap();
    state.registers.push_frame(1);
    state.with_sealed_test_list(output, |state| {
        let value = state.get_reg(output);
        let inspect = |s: &InterpreterState, count| {
            s.transient.local_lists.detach.entries[0].checked_buffer(s, value, count)
        };
        let grant = &state.transient.local_lists.detach.entries[0];
        let expected = grant.buffer.address;
        let backing = inspect(state, 0).unwrap();
        assert_eq!(backing.as_ptr().addr(), expected);
        assert!(inspect(state, 1).is_none());

        let data = backing.data_ptr().addr();
        state.cbgr_mutable_ptrs.insert(data);
        assert!(inspect(state, 0).is_none());
        state.cbgr_mutable_ptrs.remove(&data);
        for owner in [false, true] {
            let invalidate = |s: &mut InterpreterState| {
                let g = &mut s.transient.local_lists.detach.entries[0];
                let stamp = if owner { &mut g.owner } else { &mut g.buffer };
                stamp.generation ^= 1;
            };
            invalidate(state);
            assert!(inspect(state, 0).is_none());
            invalidate(state);
            assert_eq!(inspect(state, 0).unwrap().as_ptr().addr(), expected);
        }
    });
}

#[test]
fn split_issuance_and_revalidation_both_require_unique_unaliased_storage() {
    use super::{DetachedSlots, FunctionId, InterpreterState, Locals, Reg, Value, VbcModule};
    use crate::interpreter::dispatch_table::handlers::text_storage;
    use crate::value::Capabilities;

    let mut state = InterpreterState::new(VbcModule::new("split_issue".into()).into());
    let (caller, root, binding) = (FunctionId(0), Reg(1), Reg(2));
    state.call_stack.push_frame(caller, 3, 0, Reg(0)).unwrap();
    state.registers.push_frame(3);
    let value = text_storage::split_checked(
        &mut state,
        Value::from_small_string("a//z").unwrap(),
        Value::from_small_string("/").unwrap(),
    )
    .unwrap();
    state.set_reg(root, value);
    // Supply only the static slot proof. Exercise the actual split producer,
    // the allocation ledger, then a later immutable inspection of the grant.
    let mut slots = DetachedSlots::from_table(0b110, root).unwrap();
    slots.requires_entry = true;
    let issue = |s: &InterpreterState| Locals::split_grant(s, caller, root, value, slots, binding, 7);
    let grant = issue(&state).unwrap();
    assert_eq!(grant.count, 3);
    let inspect = |s: &InterpreterState| grant.checked_buffer(s, value, 3);
    let backing = inspect(&state).unwrap();
    let data = backing.data_ptr().addr();
    let owner = state
        .heap
        .get_object(value.as_ptr::<u8>().wrapping_add(super::OBJECT_HEADER_SIZE))
        .unwrap();
    let owner_addr = owner.as_ptr().addr();
    let unchanged = state.heap.stats().total_frees;
    for mut object in [owner, backing] {
        // SAFETY: this test exclusively owns both live headers. No borrowed
        // header crosses either change, and neither allocation is released.
        unsafe { object.header_mut() }.incref();
        assert!(issue(&state).is_none() && inspect(&state).is_none());
        // SAFETY: restore the sole reference after the immutable inspections.
        assert!(!unsafe { object.header_mut() }.decref());
        assert!(issue(&state).is_some() && inspect(&state).is_some());
    }
    state.cbgr_mutable_ptrs.insert(data + size_of::<Value>());
    assert!(issue(&state).is_none() && inspect(&state).is_none());
    state.cbgr_mutable_ptrs.remove(&(data + size_of::<Value>()));
    state
        .heap
        .project_object_field(owner_addr, 0, Capabilities::READ_ONLY)
        .unwrap();
    assert!(issue(&state).is_none() && inspect(&state).is_none());
    assert_eq!(state.heap.stats().total_frees, unchanged);
}

#[test]
fn last_reader_only_shared_views_and_no_physical_exports() {
    use crate::{
        TypeId, Value,
        interpreter::heap::{Heap, ProjectionEncoding},
        value::Capabilities,
    };
    let mut heap = Heap::new();
    let backing = heap.alloc_array(TypeId::LIST, 1).unwrap();
    let pointer = Value::from_ptr(backing.as_ptr());
    let owner = heap
        .alloc_with_init(TypeId::LIST, 24, |bytes| {
            for (slot, value) in
                bytes
                    .chunks_exact_mut(8)
                    .zip([Value::from_i64(1), Value::from_i64(1), pointer])
            {
                slot.copy_from_slice(&value.to_bits().to_ne_bytes());
            }
        })
        .unwrap()
        .as_ptr()
        .addr();
    let storage = backing.as_ptr().addr();
    let stamp = heap.projection_export_stamp().unwrap();
    let view = heap
        .project_sequence(
            owner,
            2,
            pointer,
            backing.data_ptr(),
            None,
            1,
            ProjectionEncoding::Value,
            Capabilities::READ_ONLY,
        )
        .unwrap();
    let slot = heap
        .project_sequence_element(view, 0, Capabilities::READ_ONLY)
        .unwrap();
    assert!(heap.only_shared_sequence_views(owner, storage));
    assert!(!heap.only_shared_sequence_views(owner, owner));
    assert_eq!(heap.projection_export_stamp(), Some(stamp));
    assert!(heap.thin_ref(slot).is_ok());
    assert_eq!(heap.projection_export_stamp(), Some(stamp + 1));
    assert!(heap.projection_address(slot).unwrap().is_some());
    assert!(heap.array_copy_view(view).unwrap().is_some());
    assert!(
        heap.projection_storage(slot, Capabilities::READ)
            .unwrap()
            .is_some()
    );
    assert_eq!(heap.projection_export_stamp(), Some(stamp + 4));
    heap.promote_exclusive_reference(slot).unwrap();
    assert!(!heap.only_shared_sequence_views(owner, storage));
    heap.revoke_projections(owner);
    assert!(heap.projection_address(slot).is_err());
    assert_eq!(heap.projection_export_stamp(), Some(stamp + 4));
    heap.project_object_field(owner, 0, Capabilities::READ_ONLY)
        .unwrap();
    assert!(!heap.only_shared_sequence_views(owner, storage));
    heap.revoke_projections(owner);
    heap.export_value_array(owner, backing.data_ptr().addr(), 8);
    assert!(!heap.only_shared_sequence_views(owner, storage));
}

#[test]
fn storage_leaf_requires_three_registers_and_an_exclusive_owner() {
    let owner = 1u64 | 1u64 << 5;
    for operands in [[2, 0, 1], [3, 5, 4]] {
        assert_eq!(storage_operands(&operands, 6, owner), Some(()));
    }
    for operands in [
        &[][..],
        &[2, 0],
        &[2, 0, 0x80],
        &[2, 0, 1, 3],
        &[6, 0, 1],
        &[2, 6, 1],
        &[2, 0, 6],
        &[2, 0x80, 128, 1],
        &[2, 3, 1],
        &[5, 0, 1],
        &[2, 0, 5],
    ] {
        assert_eq!(storage_operands(operands, 6, owner), None, "{operands:?}");
    }
}
