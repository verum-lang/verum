//! Live allocation identity alone does not grant direct array access.
use super::super::super::super::direct_record;
use super::super::live_array;
use super::*;
use crate::VbcModule;
use verum_common::layout::ALLOCATION_HEADER_SIZE;

fn array(state: &mut InterpreterState, kind: TypeId) -> (Object, Object) {
    one_slot(state, kind, 1)
}

fn one_slot(state: &mut InterpreterState, kind: TypeId, length: i64) -> (Object, Object) {
    let backing = state.heap.alloc_array(kind, 1).unwrap();
    let len = Value::from_i64(length);
    let one = Value::from_i64(1);
    let data = Value::from_ptr(backing.as_ptr());
    let owner = state
        .heap
        .alloc_with_init(TypeId::LIST, 3 * size_of::<Value>(), |bytes| {
            for (slot, value) in bytes.chunks_exact_mut(8).zip([len, one, data]) {
                slot.copy_from_slice(&value.to_bits().to_ne_bytes());
            }
        })
        .unwrap();
    (owner, backing)
}

fn access(state: &InterpreterState, ticket: &Field, list: Value, result: Value) -> bool {
    live_array(
        state,
        (&ticket.owner, &ticket.backing),
        ticket.capacity,
        ticket.length,
        list,
        result,
        ArrayAccess::Direct,
    )
    .is_some()
}

#[test]
fn a_matching_length_cannot_exceed_the_verified_backing() {
    let mut state = InterpreterState::new(VbcModule::new("short".into()).into());
    let (owner, backing) = one_slot(&mut state, TypeId::LIST, 2);
    let ticket = Field::issued(&owner, &backing, 2);
    let list = Value::from_ptr(owner.as_ptr());
    assert!(!access(&state, &ticket, list, Value::unit()));
}

#[test]
fn revalidated_arrays_keep_both_direct_record_guards() {
    let mut state = InterpreterState::new(VbcModule::new("record_access".into()).into());
    // A private constructor starts with UNIT backing. Reissue retags it LIST.
    for kind in [TypeId::UNIT, TypeId::LIST] {
        let (owner, backing) = array(&mut state, kind);
        let data = Value::from_ptr(backing.as_ptr());
        let list = Value::from_ptr(owner.as_ptr());
        let ticket = Field::issued(&owner, &backing, 1);
        let check = |state: &InterpreterState, allowed: bool| {
            live_array(
                state,
                (&ticket.owner, &ticket.backing),
                ticket.capacity,
                ticket.length,
                list,
                Value::unit(),
                ArrayAccess::LocalDrop,
            )
            .expect("both allocation identities must still match");
            let ordinary = [list, data]
                .into_iter()
                .all(|p| direct_record(state, p).is_some());
            assert_eq!(ordinary, allowed);
            assert_eq!(access(state, &ticket, list, Value::unit()), ordinary);
        };
        check(&state, true);
        for addr in [owner.as_ptr().addr(), backing.as_ptr().addr()] {
            state.cbgr_mutable_ptrs.insert(addr);
            check(&state, false);
            state.cbgr_mutable_ptrs.remove(&addr);

            for base in [addr, addr - ALLOCATION_HEADER_SIZE as usize] {
                state.cbgr_allocations.insert(base);
                check(&state, false);
                state.cbgr_allocations.remove(&base);
            }

            // A one-past-end address is accessible, an interior byte is not.
            state.cbgr_bridge_extents.insert(addr - 1, 1);
            check(&state, true);
            state.cbgr_bridge_extents.insert(addr - 1, 2);
            check(&state, false);
            state.cbgr_bridge_extents.remove(&(addr - 1));
            check(&state, true);
        }
    }
}

#[test]
fn direct_arrays_require_both_issued_headers_in_this_heap() {
    let mut state = InterpreterState::new(VbcModule::new("local".into()).into());
    let other = InterpreterState::new(VbcModule::new("foreign".into()).into());
    let (owner, backing) = array(&mut state, TypeId::LIST);
    let (other_owner, other_backing) = array(&mut state, TypeId::LIST);
    let list = Value::from_ptr(owner.as_ptr());
    let ticket = Field::issued(&owner, &backing, 1);
    let valid = |t: &Field| access(&state, t, list, Value::unit());
    assert!(valid(&ticket));
    assert!(!access(&other, &ticket, list, Value::unit()));
    assert!(!access(
        &state,
        &ticket,
        Value::cbgr_regref(0, 1, false),
        Value::unit()
    ));
    assert!(!valid(&Field::issued(&other_owner, &backing, 1)));
    assert!(!valid(&Field::issued(&owner, &other_backing, 1)));
    for object in [&owner, &backing] {
        let mismatches: [fn(&mut Allocation); 3] = [
            |a| a.generation ^= 1,
            |a| a.epoch ^= 1,
            |a| a.kind = TypeId::UNIT,
        ];
        for change in mismatches {
            let mut stale = Field::issued(&owner, &backing, 1);
            if object.as_ptr() == owner.as_ptr() {
                change(&mut stale.owner);
            } else {
                change(&mut stale.backing);
            }
            assert!(!valid(&stale));
        }
        assert!(!access(
            &state,
            &ticket,
            list,
            Value::from_ptr(object.as_ptr())
        ));
        assert!(valid(&ticket));
    }
}

#[test]
fn record_retirement_rechecks_every_field_and_late_witness_before_any_release() {
    use crate::{
        FunctionDescriptor, Instruction as I, TypeRef,
        bytecode::{decode_instruction, encode_instructions_with_fixup},
        instruction::RegRange,
        interpreter::{InterpreterConfig, InterpreterImage},
        types::{FieldDescriptor, TypeDescriptor, TypeKind},
    };
    use verum_common::Heap;

    const RECORD: TypeId = TypeId(TypeId::FIRST_USER);
    const OUT: Reg = Reg(0);
    const BINDING: Reg = Reg(1);
    const NUM: TypeRef = TypeRef::Concrete(TypeId::INT);
    #[derive(Debug, PartialEq)]
    enum Case {
        Clear,
        Swapped,
        Substituted,
        RecordBridge,
        OwnerBridge(usize),
        BufferLoan(usize),
        PendingWitness,
        ChangedImage,
        Readmitted,
        Interrupted,
    }

    // Equal layouts and sizes leave the allocation identity as the distinguishing fact.
    for case in [
        Case::Clear,
        Case::Swapped,
        Case::Substituted,
        Case::RecordBridge,
        Case::OwnerBridge(0),
        Case::OwnerBridge(1),
        Case::BufferLoan(0),
        Case::BufferLoan(1),
        Case::PendingWitness,
        Case::ChangedImage,
        Case::Readmitted,
        Case::Interrupted,
    ] {
        let mut module = VbcModule::new("retire_fields".into());
        let mut descriptor = TypeDescriptor {
            id: RECORD,
            kind: TypeKind::Record,
            name: module.intern_string("Packet"),
            ..Default::default()
        };
        for (index, name) in ["left", "right"].into_iter().enumerate() {
            let ty = TypeRef::Array {
                element: Heap::new(NUM),
                length: 1,
            };
            descriptor.fields.push(FieldDescriptor {
                name: module.intern_string(name),
                declaration_type: Some(ty.clone()),
                type_ref: ty,
                offset: (index * size_of::<Value>()) as u32,
                ..Default::default()
            });
        }
        module.types.push(descriptor);
        let mut caller = FunctionDescriptor::new(module.intern_string("caller"));
        caller.id = FunctionId(0);
        caller.return_type = NUM;
        caller.register_count = 3;
        caller.bytecode_length = encode_instructions_with_fixup(
            &[
                I::Call {
                    dst: OUT,
                    func_id: 1,
                    args: RegRange::default(),
                },
                I::Mov {
                    src: OUT,
                    dst: BINDING,
                },
                I::LoadI {
                    dst: Reg(2),
                    value: 0,
                },
                I::DropTyped {
                    src: BINDING,
                    type_ref: TypeRef::Concrete(RECORD),
                },
                I::Ret { value: Reg(2) },
            ],
            &mut module.bytecode,
        ) as u32;
        module.add_function(caller);
        let mut producer = FunctionDescriptor::new(module.intern_string("producer"));
        producer.id = FunctionId(1);
        producer.register_count = 1;
        producer.return_type = TypeRef::Concrete(RECORD);
        producer.bytecode_offset = module.bytecode.len() as u32;
        encode_instructions_with_fixup(
            &[
                I::New {
                    dst: OUT,
                    type_id: RECORD.0,
                    field_count: 2,
                },
                I::Ret { value: OUT },
            ],
            &mut module.bytecode,
        );
        producer.bytecode_length = module.bytecode.len() as u32 - producer.bytecode_offset;
        module.add_function(producer);
        module.finalize_header();
        let mut resume = 0;
        decode_instruction(&module.bytecode, &mut resume).unwrap();
        let mut state = InterpreterImage::from_linked(module.into())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap()
            .state;
        state
            .call_stack
            .push_frame(FunctionId(0), 3, 0, OUT)
            .unwrap();
        state.registers.push_frame(3);
        // Mirror fresh dispatch before the zero-argument caller checks its
        // parameter convention. No register write has prepared direct access.
        assert!(!state.transient.enter(0, &state.module));
        Locals::begin_dispatch(&mut state);
        assert!(state.registers.direct_access());
        state
            .call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        state.set_pc(resume as u32);
        state
            .call_stack
            .push_frame(FunctionId(1), 1, resume as u32, OUT)
            .unwrap();
        let base = state.registers.push_frame(1);
        state
            .call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;

        // Exercise actual ticket publication and retirement. No reader ever
        // receives the synthetic record and no release is called on test handles.
        let pairs = [
            array(&mut state, TypeId::LIST),
            array(&mut state, TypeId::LIST),
        ];
        let values = pairs
            .each_ref()
            .map(|(owner, _)| Value::from_ptr(owner.as_ptr()));
        let record = state
            .heap
            .alloc_with_init(RECORD, 2 * size_of::<Value>(), |data| {
                for (slot, value) in data.chunks_exact_mut(size_of::<Value>()).zip(values) {
                    slot.copy_from_slice(&value.to_bits().to_ne_bytes());
                }
            })
            .unwrap();
        let fields = std::array::from_fn(|i| pairs.get(i).map(|(a, b)| Field::issued(a, b, 1)));
        Locals::transferred(&mut state, &record, fields).expect("a live dense two-field ticket");
        state.call_stack.pop_frame().unwrap();
        state.registers.pop_frame(base);
        let value = Value::from_ptr(record.as_ptr());
        state.set_reg(OUT, value);
        state.set_reg(BINDING, value);
        match case {
            Case::Clear => {}
            Case::Swapped => state.transient.local_lists.records.active[0]
                .fields
                .swap(0, 1),
            Case::Substituted => {
                let (owner, backing) = &pairs[0];
                state.transient.local_lists.records.active[0].fields[1] =
                    Some(Field::issued(owner, backing, 1));
            }
            Case::RecordBridge => {
                state.cbgr_mutable_ptrs.insert(record.as_ptr().addr());
            }
            Case::OwnerBridge(i) => {
                state.cbgr_mutable_ptrs.insert(pairs[i].0.as_ptr().addr());
            }
            Case::BufferLoan(i) => {
                let obj = &pairs[i].1;
                state.heap.export_value_array(
                    obj.as_ptr().addr(),
                    obj.data_ptr().addr(),
                    size_of::<Value>(),
                );
            }
            Case::PendingWitness => state.pending_call_witness = Some([NUM].into()),
            Case::ChangedImage => state.module = (*state.module).clone().into(),
            Case::Readmitted => {
                assert_eq!(state.transient.local_lists.records.plans.len(), 1);
                state.module = (*state.module).clone().into();
                state
                    .transient
                    .admit(&state.module, state.module.functions.len());
                assert!(state.transient.local_lists.records.plans.is_empty());
                assert!(state.transient.local_lists.records.active.is_empty());
            }
            Case::Interrupted => {
                state.transient.local_lists.interrupt();
                assert!(state.transient.local_lists.records.active.is_empty());
            }
        }
        let frees = state.heap.stats().total_frees;
        let retired = Locals::retiring_record(&mut state, BINDING, value);
        assert_eq!(retired.is_some(), case == Case::Clear, "{case:?}");
        assert_eq!(state.heap.stats().total_frees, frees);
        assert!(state.transient.local_lists.records.active.is_empty());
        for (owner, backing) in pairs {
            assert!(state.heap.contains(owner.as_ptr()) && state.heap.contains(backing.as_ptr()));
        }
    }
}

#[test]
fn constructor_and_reissued_storage_recheck_words_after_an_erased_store() {
    use crate::interpreter::dispatch_table::{exact_f64, handlers::memory_collections};

    let mut state = InterpreterState::new(VbcModule::new("array_store".into()).into());
    state
        .call_stack
        .push_frame(FunctionId(0), 3, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(3);
    state.registers.prepare_entry();
    let (other, _buffer) = array(&mut state, TypeId::LIST);
    let alias = Value::from_ptr(other.as_ptr());
    let boxed = exact_f64(0x7ff8_0000_0000_0001, "LoadF").unwrap();
    assert!(boxed.is_nan_float() && !boxed.is_float());
    let one = Value::from_f64(1.0);

    // Exercise the actual SetE handler without assuming that a particular
    // loan graph accepts an arbitrary pointer as a numeric store.
    for kind in [TypeId::UNIT, TypeId::LIST] {
        let (owner, backing) = array(&mut state, kind);
        let list = Value::from_ptr(owner.as_ptr());
        let ticket = Field::issued(&owner, &backing, 1);
        let epoch = state.heap.current_epoch();
        state.set_reg(Reg(0), list);
        state.set_reg(Reg(1), Value::from_i64(0));
        for (value, accepted) in [
            (one, true),
            (alias, false),
            (one, true),
            (boxed, false),
            (one, true),
        ] {
            state.set_reg(Reg(2), value);
            memory_collections::set_index(&mut state, Reg(0), Reg(1), Reg(2)).unwrap();
            assert_eq!(state.heap.current_epoch(), epoch);
            assert_eq!(
                u64::from_ne_bytes(backing.data_slice()[..8].try_into().unwrap()),
                value.to_bits()
            );
            super::super::live_array_storage(
                &state,
                &ticket.owner,
                &ticket.backing,
                ticket.capacity,
                ticket.length,
                list,
                Value::unit(),
            )
            .expect("same allocations and shape");
            assert!(direct_record(&state, list).is_some());
            assert!(direct_record(&state, Value::from_ptr(backing.as_ptr())).is_some());
            assert_eq!(access(&state, &ticket, list, Value::unit()), accepted);
        }
    }
}

#[test]
fn scalar_prefix_checks_every_lane_and_only_the_live_extent() {
    use super::super::scalar_prefix;
    use crate::interpreter::dispatch_table::exact_f64;

    let mut state = InterpreterState::new(VbcModule::new("scalar_words".into()).into());
    let (other, _) = array(&mut state, TypeId::LIST);
    let boxed = exact_f64(0x7ff8_0000_0000_0001, "LoadF").unwrap();
    let signaling = Value::from_bits(f64::INFINITY.to_bits() | 1);
    for (word, valid) in [
        (Value::from_f64(-0.0), true),
        (Value::from_f64(f64::INFINITY), true),
        (Value::from_f64(f64::NEG_INFINITY), true),
        (signaling, true),
        (Value::from_i64(-7), true),
        (Value::from_i64(i64::MAX), true),
        (Value::from_i128(i128::MIN), true),
        (Value::from_bool(false), true),
        (boxed, false),
        (Value::unit(), false),
        (Value::from_small_string("x").unwrap(), false),
        (Value::cbgr_regref(0, 1, false), false),
        (Value::from_ptr(other.as_ptr()), false),
    ] {
        // Two complete groups and a final slot. A tagged word at either
        // group boundary must reach the same predicate as the last slot.
        for i in 0..17 {
            let mut cells = [Value::from_f64(2.0); 17];
            cells[i] = word;
            let backing = state
                .heap
                .alloc_with_init(TypeId::LIST, size_of_val(&cells), |bytes| {
                    for (slot, value) in bytes.chunks_exact_mut(8).zip(cells) {
                        slot.copy_from_slice(&value.to_bits().to_ne_bytes());
                    }
                })
                .unwrap();
            assert!(scalar_prefix(&backing, i).is_some());
            for len in [i + 1, 17] {
                assert_eq!(
                    scalar_prefix(&backing, len).is_some(),
                    valid,
                    "i={i}, len={len}"
                );
            }
            assert!(scalar_prefix(&backing, 18).is_none());
        }
    }
}
