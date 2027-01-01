use super::storage_operands;

#[test]
fn sealed_reader_group_must_be_disjoint_from_every_live_entry() {
    use super::{
        Allocation, Detach, DetachedSlots, FunctionId, Grant, Pending, Phase, Reg, Value,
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
    let accepts = |ledger: &Detach| {
        ledger.permits_group_slots(caller, Reg(0), &writes, 71, |_| true)
    };
    assert!(!accepts(&ledger));
    ledger.reserve(entry(3)).unwrap();
    ledger.reserve(entry(10)).unwrap();
    assert!(accepts(&ledger));
    assert!(!ledger.permits_group_slots(caller, Reg(0), &writes, 71, |g| g.output != Reg(10)));
    assert!(!ledger.permits_group_slots(caller, Reg(0), &writes, 70, |_| true));
    assert!(!ledger.permits_group_slots(caller, Reg(8), &writes, 71, |_| true));
    for slot in [3, 4, 10, 11] {
        assert!(!ledger.permits_group_slots(caller, Reg(slot), &writes, 71, |_| true));
        let mut conflict = writes;
        conflict[1].0 = Reg(slot);
        assert!(!ledger.permits_group_slots(caller, Reg(0), &conflict, 71, |_| true));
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
        assert!(entry.header(self, value, 0).is_some());
    }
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
