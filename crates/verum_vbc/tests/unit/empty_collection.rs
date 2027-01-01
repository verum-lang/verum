use super::*;
use crate::{FunctionId, VbcModule, instruction::Reg, interpreter::InterpreterError};
use heap::{MAX_ALLOCATION_SIZE, OBJECT_HEADER_SIZE, ObjectFlags};

const WORD: usize = size_of::<Value>();

fn slot(object: &heap::Object, i: usize) -> u64 {
    let bytes = &object.data_slice()[i * WORD..(i + 1) * WORD];
    u64::from_ne_bytes(bytes.try_into().unwrap())
}

fn check(storage: Storage, ty: TypeId, slots: usize) {
    let mut s = InterpreterState::new(VbcModule::new("empty_collection".into()).into());
    s.config.count_instructions = true;
    s.call_stack
        .push_frame(FunctionId(0), 1, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(1);
    s.registers.prepare_entry();
    let (owner, data) = storage.allocate(&mut s, 16).unwrap();
    let value = Value::from_ptr(owner.as_ptr());
    s.set_reg(Reg(0), value);
    let register = s.registers.get_generation_epoch(0);
    let loans = [&owner, &data].map(|o| (o, o.generation(), o.epoch()));
    let live = (s.heap.object_count(), s.heap.allocated());
    let opening = s.heap.stats().clone();
    let counted = s.stats.allocations;
    let header = OBJECT_HEADER_SIZE + slots * WORD;
    let stride = if ty == TypeId::LIST { WORD } else { 2 * WORD };
    let oversized = MAX_ALLOCATION_SIZE / stride + 1;
    let validate = |s: &mut InterpreterState| {
        for (object, generation, epoch) in loans {
            s.heap
                .validate_reference(object, generation, epoch)
                .unwrap();
        }
    };

    for attempt in 1..=16 {
        // Both failures precede any reservation of the backing bytes.
        let overflow = attempt % 2 == 0;
        let capacity = if overflow { usize::MAX } else { oversized };
        let err = storage.allocate(&mut s, capacity).unwrap_err();
        if overflow {
            assert!(matches!(
                err,
                InterpreterError::AllocationTooLarge {
                    requested: usize::MAX,
                    max_allowed: MAX_ALLOCATION_SIZE
                }
            ));
        } else {
            assert!(
                matches!(err, InterpreterError::OutOfMemory { requested, .. }
                if requested == oversized * stride)
            );
        }
        assert_eq!((s.heap.object_count(), s.heap.allocated()), live);
        assert_eq!(s.get_reg(Reg(0)).bits(), value.bits());
        assert_eq!(s.registers.get_generation_epoch(0), register);
        validate(&mut s);
        let stats = s.heap.stats();
        assert_eq!(stats.total_allocs - opening.total_allocs, attempt);
        assert_eq!(stats.total_frees - opening.total_frees, attempt);
        assert_eq!(
            stats.total_bytes - opening.total_bytes,
            attempt * header as u64
        );
        assert_eq!(s.stats.allocations - counted, attempt);
    }

    let (new, backing) = storage.allocate(&mut s, 32).unwrap();
    assert_eq!(s.heap.object_count(), live.0 + 2);
    assert_eq!(
        s.heap.allocated(),
        live.1 + header + OBJECT_HEADER_SIZE + 32 * stride
    );
    assert_eq!(s.stats.allocations - counted, 18);
    assert_eq!(s.heap.stats().total_allocs - opening.total_allocs, 18);
    assert_eq!(s.heap.stats().total_frees - opening.total_frees, 16);
    validate(&mut s);
    for (desc, body, cap) in [(&owner, &data, 16), (&new, &backing, 32)] {
        assert_eq!(desc.type_id(), ty);
        assert_eq!(desc.size() as usize, slots * WORD);
        assert_eq!(slot(desc, 0), Value::from_i64(0).bits());
        assert_eq!(slot(desc, 1), Value::from_i64(cap as i64).bits());
        assert_eq!(slot(desc, 2), Value::from_ptr(body.as_ptr()).bits());
        if slots == 4 {
            assert_eq!(slot(desc, 3), Value::from_i64(0).bits());
        }
        assert_eq!(body.size() as usize, cap * stride);
        if ty == TypeId::LIST {
            assert_eq!(body.type_id(), TypeId::LIST);
        } else {
            assert_eq!(body.type_id(), TypeId::UNIT);
            assert!(body.header().flags.contains(ObjectFlags::HASH_BUCKETS));
            for i in 0..cap {
                assert_eq!(slot(body, 2 * i), Value::VACANT_HASH_KEY.bits());
                assert_eq!(slot(body, 2 * i + 1), Value::unit().bits());
            }
        }
    }
}

#[test]
fn failed_list_reservations_preserve_live_owners() {
    check(Storage::List, TypeId::LIST, 3);
}

#[test]
fn failed_hash_reservations_preserve_owners_and_both_table_layouts() {
    check(Storage::Map, TypeId::MAP, 3);
    check(Storage::Set, TypeId::SET, 3);
    check(Storage::MethodMap, TypeId::MAP, 4);
    check(Storage::MethodSet, TypeId::SET, 4);
}

#[test]
fn invalid_initial_prefix_does_not_retry_as_an_empty_list() {
    let mut s = InterpreterState::new(VbcModule::new("invalid_seed".into()).into());
    let error = Storage::List
        .allocate_with(&mut s, 8, Some((9, Value::from_i64(1))), |_| None)
        .unwrap_err();
    assert!(matches!(error, InterpreterError::InvalidOperand { .. }));
    assert_eq!(s.heap.object_count(), 0);
    let stats = s.heap.stats();
    assert_eq!((stats.total_allocs, stats.total_frees), (1, 1));
    let (owner, _) = Storage::List.allocate(&mut s, 8).unwrap();
    assert_eq!(slot(&owner, 0), Value::from_i64(0).bits());
}
