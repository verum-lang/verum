//! The same DropTyped site can run with fresh owners, images and witnesses.
//! Observe the operand cursor, register generations and actual releases.
use super::{Fixture, VALUE_BYTES, handle_drop_typed, prepare_generic_drop};
use crate::{
    Reg, Value,
    interpreter::{
        InterpreterError, InterpreterResult, dispatch_table::DispatchResult,
        state::PendingException,
    },
    types::{
        CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeId, TypeKind,
        TypeParamDescriptor, TypeParamId, TypeRef, VariantDescriptor, VariantKind,
    },
};
use std::sync::Arc;

const RECORD: TypeId = TypeId(TypeId::FIRST_USER);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

fn declare_record(fixture: &mut Fixture, last: TypeRef) {
    let module = Arc::make_mut(&mut fixture.state.module);
    let mut record = TypeDescriptor {
        id: RECORD,
        name: module.intern_string("Triple"),
        kind: TypeKind::Record,
        size: (3 * VALUE_BYTES) as u32,
        alignment: VALUE_BYTES as u32,
        ..Default::default()
    };
    for (index, ty) in [INT, INT, last].into_iter().enumerate() {
        record.fields.push(FieldDescriptor {
            name: module.intern_string(["a", "b", "c"][index]),
            offset: (index * VALUE_BYTES) as u32,
            type_ref: ty.clone(),
            declaration_type: Some(ty),
            ..Default::default()
        });
    }
    module.types.push(record);
}

fn record(last: TypeRef) -> Fixture {
    let mut fixture = Fixture::new();
    declare_record(&mut fixture, last);
    fixture.prepare_typed_drop(Value::unit(), TypeRef::Concrete(RECORD));
    fixture
}

fn triple(fixture: &mut Fixture, owner: TypeId, last: Value) -> Value {
    let object = fixture.object(owner, &[Value::from_i64(1), Value::from_i64(2), last]);
    Value::from_ptr(object.as_ptr())
}

fn run(fixture: &mut Fixture, value: Value, work: usize) -> InterpreterResult<()> {
    let state = &mut fixture.state;
    // Only the operands are replayed. Rewriting bytecode with Arc::make_mut
    // here could replace the image and hide a stale lookup on the second call.
    state.set_pc(2);
    state.set_reg(Reg(0), value);
    state.set_reg(Reg(1), Value::from_i64(71));
    let pending = state.current_exception.is_some();
    state.config.typed_copy_limits.max_work = work;
    let generation = state.registers.get_generation(0);
    let sibling = state.registers.get_generation(1);
    let frees = state.heap.stats().total_frees;
    let result = handle_drop_typed(state);
    assert_eq!(state.pc() as usize, state.module.bytecode.len());
    assert_eq!(state.registers.get_generation(1), sibling);
    assert_eq!(state.get_reg(Reg(1)).try_as_i64(), Some(71));
    if pending {
        assert!(
            matches!(&state.current_exception, Some(PendingException::Thrown(v))
            if v.try_as_i64() == Some(73))
        );
    } else {
        assert!(state.current_exception.is_none());
    }
    match result {
        Ok(DispatchResult::Continue) => {
            assert!(state.get_reg(Reg(0)).is_unit());
            assert_eq!(state.registers.get_generation(0), generation + 1);
            Ok(())
        }
        Ok(_) => panic!("unexpected control transfer from record destruction"),
        Err(error) => {
            assert_eq!(state.get_reg(Reg(0)).to_bits(), value.to_bits());
            assert_eq!(state.registers.get_generation(0), generation);
            assert_eq!(state.heap.stats().total_frees, frees);
            Err(error)
        }
    }
}

fn budget_error(result: InterpreterResult<()>) {
    assert!(
        matches!(result, Err(InterpreterError::InvalidOperand { ref message })
        if message == "typed destruction exceeds its runtime work budget"),
        "{result:?}"
    );
}

fn declared_map(f: &mut Fixture, value: TypeRef) -> TypeRef {
    let module = Arc::make_mut(&mut f.state.module);
    let mut map = TypeDescriptor {
        id: RECORD,
        name: module.intern_string("Map"),
        origin_module: Some(module.intern_string("core.collections.map")),
        kind: TypeKind::Record,
        resource_discipline: verum_common::ResourceDiscipline::Unrestricted,
        ..Default::default()
    };
    for (id, name) in [(0, "K"), (1, "V")] {
        map.type_params.push(TypeParamDescriptor {
            id: TypeParamId(id),
            name: module.intern_string(name),
            ..Default::default()
        });
    }
    module.types.push(map);
    TypeRef::Instantiated {
        base: RECORD,
        args: [INT, value].into(),
    }
}

#[test]
fn flat_map_queues_its_own_header_after_the_last_payload() {
    use super::super::{empty_collection::Storage, flat_map};
    let mut f = Fixture::new();
    let map = declared_map(&mut f, TypeRef::Concrete(TypeId::TEXT));
    f.prepare_typed_drop(Value::unit(), map);
    let baseline = (f.state.heap.object_count(), f.state.heap.allocated());
    for storage in [Storage::Map, Storage::MethodMap] {
        for populated in [false, true] {
            let (owner, backing) = storage.allocate(&mut f.state, 4).unwrap();
            let value = Value::from_ptr(owner.as_ptr());
            let key = Value::from_i64(7);
            let mut work = 2;
            if populated {
                let text = f.state.heap.alloc_text(b"owned by the map").unwrap();
                let payload = Value::from_ptr(text.as_ptr());
                let flat_map::Insertion::Inserted(slot) =
                    flat_map::insert(&mut f.state, value, key, payload, true).unwrap()
                else {
                    panic!("fresh bucket")
                };
                flat_map::borrow_slot(
                    &mut f.state,
                    value,
                    slot,
                    crate::value::Capabilities::READ_ONLY,
                )
                .unwrap();
                work += 2;
            }
            let address = owner.as_ptr() as usize;
            f.state.current_exception =
                populated.then(|| PendingException::Thrown(Value::from_i64(73)));
            budget_error(run(&mut f, value, work - 1));
            assert!(f.state.heap.contains(owner.as_ptr()));
            assert!(f.state.heap.contains(backing.as_ptr()));
            assert_eq!(f.state.heap.has_projections(address), populated);
            run(&mut f, value, work).unwrap();
            assert!(!f.state.heap.contains(owner.as_ptr()));
            assert!(!f.state.heap.contains(backing.as_ptr()));
            assert!(!f.state.heap.has_projections(address));
            assert_eq!(
                (f.state.heap.object_count(), f.state.heap.allocated()),
                baseline
            );
            f.state.current_exception = None;
        }
    }
}

#[test]
fn warm_map_drop_keeps_borrows_on_refusal_and_needs_the_exact_image() {
    use super::super::{empty_collection::Storage, flat_map};
    let mut f = Fixture::new();
    let map = declared_map(&mut f, TypeRef::Concrete(TypeId::TEXT));
    f.prepare_typed_drop(Value::unit(), map.clone());
    let first = Storage::Map.construct(&mut f.state, 4).unwrap();
    run(&mut f, first, 2).unwrap();
    let (owner, buckets) = Storage::Map.allocate(&mut f.state, 4).unwrap();
    let address = owner.as_ptr() as usize;
    let value = Value::from_ptr(owner.as_ptr());
    let text = f.state.heap.alloc_text(b"live across interruption").unwrap();
    let payload = Value::from_ptr(text.as_ptr());
    let flat_map::Insertion::Inserted(slot) =
        flat_map::insert(&mut f.state, value, Value::from_i64(7), payload, true).unwrap()
    else {
        panic!("fresh bucket")
    };
    flat_map::borrow_slot(
        &mut f.state,
        value,
        slot,
        crate::value::Capabilities::READ_ONLY,
    )
    .unwrap();
    f.state.current_exception = Some(PendingException::Thrown(Value::from_i64(73)));
    budget_error(run(&mut f, value, 3));
    // Exercise the execution-side guard independently of validation.
    let plan = crate::drop_plan::build(&f.state.module, &map).unwrap();
    budget_error(super::super::cbgr::execute_typed_drop(&mut f.state, value, &plan));
    assert!(f.state.heap.has_projections(address));

    // The same opcode, nominal ID, name and carrier cannot authorize a
    // different declaration. Keep the old image live during replacement.
    let original = Arc::clone(&f.state.module);
    let module = Arc::make_mut(&mut f.state.module);
    let origin = module.intern_string("user.collections");
    let desc = module.types.iter_mut().find(|ty| ty.id == RECORD).unwrap();
    desc.origin_module = Some(origin);
    assert_eq!(original.bytecode, f.state.module.bytecode);
    assert!(matches!(
        run(&mut f, value, 4),
        Err(InterpreterError::Panic { message }) if message.contains("nominal owner mismatch")
    ));
    assert!(f.state.heap.has_projections(address));
    for object in [&owner, &buckets, &text] {
        assert!(f.state.heap.contains(object.as_ptr()));
    }
    f.state.module = original;
    run(&mut f, value, 4).unwrap();
    assert!(!f.state.heap.has_projections(address));
    for object in [&owner, &buckets, &text] {
        assert!(!f.state.heap.contains(object.as_ptr()));
    }
}

#[test]
fn flat_map_repeated_typed_text_copies_release_only_their_own_storage() {
    use super::super::{copy_typed, empty_collection::Storage, flat_map};
    let mut f = Fixture::new();
    let map = declared_map(&mut f, TypeRef::Concrete(TypeId::TEXT));
    f.prepare_typed_drop(Value::unit(), map.clone());
    let live = |f: &Fixture| {
        (
            f.state.heap.object_count(),
            f.state.heap.allocated(),
            f.state.cbgr_bridge_extents.len(),
        )
    };
    let baseline = live(&f);
    let source = Storage::Map.construct(&mut f.state, 4).unwrap();
    let text = f.state.heap.alloc_text(b"original payload").unwrap();
    let payload = Value::from_ptr(text.as_ptr());
    let flat_map::Insertion::Inserted(slot) =
        flat_map::insert(&mut f.state, source, Value::from_i64(7), payload, true).unwrap()
    else {
        panic!("fresh bucket")
    };
    flat_map::borrow_slot(
        &mut f.state,
        source,
        slot,
        crate::value::Capabilities::READ_ONLY,
    )
    .unwrap();
    let populated = live(&f);
    let work = f.state.config.typed_copy_limits.max_work;
    for _ in 0..8 {
        let copy = copy_typed::copy_declared(&mut f.state, source, &map).unwrap();
        assert_ne!(copy, source);
        // Single managed TEXT_INLINE clone (T6962) allocates no CBGR bridge extent
        // while still creating an independent Map + backing + Text copy (+3 objects).
        assert_eq!(live(&f).0, populated.0 + 3);
        assert_eq!(live(&f).2, populated.2);
        run(&mut f, copy, work).unwrap();
        assert_eq!(live(&f), populated);
        assert!(f.state.heap.has_projections(source.as_ptr::<u8>() as usize));
        assert!(f.state.heap.contains(text.as_ptr()));
        assert_eq!(
            f.state.read_text(payload).as_deref(),
            Some("original payload")
        );
    }
    run(&mut f, source, work).unwrap();
    assert_eq!(live(&f), baseline);
}

#[test]
fn map_payload_destructor_cannot_recursively_consume_its_parent() {
    use super::super::{empty_collection::Storage, flat_map, panic_runtime};
    use crate::{
        bytecode::encode_instruction,
        instruction::Instruction,
        module::{FunctionDescriptor, FunctionId, ParamDescriptor},
    };

    const PAYLOAD: TypeId = TypeId(TypeId::FIRST_USER + 1);
    let mut f = Fixture::new();
    let map = declared_map(&mut f, TypeRef::Concrete(PAYLOAD));
    f.prepare_typed_drop(Value::unit(), map.clone());
    let module = Arc::make_mut(&mut f.state.module);
    let mut payload = TypeDescriptor {
        id: PAYLOAD,
        name: module.intern_string("Payload"),
        kind: TypeKind::Record,
        size: VALUE_BYTES as u32,
        alignment: VALUE_BYTES as u32,
        drop_fn: Some(1),
        ..Default::default()
    };
    payload.fields.push(FieldDescriptor {
        name: module.intern_string("parent"),
        type_ref: map.clone(),
        declaration_type: Some(map.clone()),
        ..Default::default()
    });
    module.types.push(payload);
    let receiver = TypeRef::reference(
        TypeRef::Concrete(PAYLOAD),
        Mutability::Mutable,
        CbgrTier::Tier0,
    );
    let mut destructor = FunctionDescriptor::new(module.intern_string("Payload.drop"));
    destructor.id = FunctionId(1);
    destructor.register_count = 2;
    destructor.params.push(ParamDescriptor {
        type_ref: receiver.clone(),
        ..Default::default()
    });
    destructor.semantic_params = Some([Some(receiver)].into_iter().collect());
    destructor.bytecode_offset = module.bytecode.len() as u32;
    // Deliberately forge a second owner in the payload. The callback runs
    // under a fresh DropTyped validation after its parent detached the table.
    for op in [
        Instruction::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        Instruction::DropTyped {
            src: Reg(1),
            type_ref: map,
        },
        Instruction::RetV,
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    destructor.bytecode_length = module.bytecode.len() as u32 - destructor.bytecode_offset;
    module.add_function(destructor);

    for storage in [Storage::Map, Storage::MethodMap] {
        let (owner, buckets) = storage.allocate(&mut f.state, 4).unwrap();
        let value = Value::from_ptr(owner.as_ptr());
        let element = f.object(PAYLOAD, &[value]);
        flat_map::insert(
            &mut f.state,
            value,
            Value::from_i64(3),
            Value::from_ptr(element.as_ptr()),
            true,
        )
        .unwrap();
        f.state.set_pc(2);
        f.state.set_reg(Reg(0), value);
        let generation = f.state.registers.get_generation(0);
        let depth = f.state.call_stack.depth();
        let Err(error) = handle_drop_typed(&mut f.state) else {
            panic!("the payload destructor must not take ownership twice")
        };
        assert!(
            panic_runtime::panic_class_message(&error)
                .is_some_and(|message| message.contains("Map destruction already in progress")),
            "{error:?}"
        );
        assert_eq!(f.state.call_stack.depth(), depth);
        assert!(f.state.get_reg(Reg(0)).is_unit());
        assert_eq!(f.state.registers.get_generation(0), generation + 1);
        for object in [&owner, &buckets, &element] {
            assert!(!f.state.heap.contains(object.as_ptr()));
        }
    }
}

#[test]
fn flat_map_detached_for_payload_drop_rejects_reentry_and_a_changed_owner() {
    use super::super::{empty_collection::Storage, flat_map};
    let mut f = Fixture::new();
    let map = declared_map(&mut f, INT);
    f.prepare_typed_drop(Value::unit(), map);
    for change in ["none", "epoch", "replaced"] {
        let (owner, backing) = Storage::Map.allocate(&mut f.state, 4).unwrap();
        let value = Value::from_ptr(owner.as_ptr());
        let mut queued = None;
        flat_map::take_entries(&mut f.state, value, |receipt, _| {
            queued = Some(receipt);
            Ok(())
        })
        .unwrap();
        assert!(!f.state.heap.contains(backing.as_ptr()));
        // Re-enter through the actual DropTyped handler before the pending
        // release runs. The second path must leave the owner and slot intact.
        assert!(run(&mut f, value, 16).is_err());
        assert!(
            flat_map::insert(
                &mut f.state,
                value,
                Value::from_i64(7),
                Value::from_i64(8),
                true
            )
            .is_err()
        );
        assert!(f.state.heap.contains(owner.as_ptr()));
        let receipt = queued.unwrap();
        if change == "none" {
            // Advancing the issuer does not change the surviving allocation.
            f.state.heap.advance_epoch();
            receipt.retire(&mut f.state).unwrap();
            assert!(!f.state.heap.contains(owner.as_ptr()));
        } else {
            if change == "epoch" {
                // SAFETY: simulate address and generation reuse in another
                // epoch without waiting for the allocator counter to wrap.
                unsafe {
                    (*owner.as_ptr()).epoch = owner.epoch().wrapping_add(1);
                }
            } else {
                // SAFETY: install a live replacement table in our three-slot
                // test descriptor, without changing its issuing generation.
                let fresh = f.state.heap.alloc_hash_buckets(4).unwrap();
                let fields = owner.data_ptr().cast::<Value>();
                unsafe {
                    fields.add(1).write(Value::from_i64(4));
                    fields.add(2).write(Value::from_ptr(fresh.as_ptr()));
                }
            }
            let live = f.state.heap.object_count();
            assert!(receipt.retire(&mut f.state).is_err());
            assert_eq!(f.state.heap.object_count(), live);
            assert!(f.state.heap.contains(owner.as_ptr()));
        }
    }
}

#[test]
fn flat_map_rejects_a_second_owner_before_detaching_any_bucket() {
    use super::super::empty_collection::Storage;
    for same_header in [true, false] {
        let mut f = Fixture::new();
        let map = declared_map(&mut f, INT);
        f.prepare_typed_drop(Value::unit(), TypeRef::Tuple([map.clone(), map].into()));
        let (owner, backing) = Storage::Map.allocate(&mut f.state, 4).unwrap();
        let first = Value::from_ptr(owner.as_ptr());
        let second = if same_header {
            first
        } else {
            Value::from_ptr(
                f.object(
                    TypeId::MAP,
                    &[
                        Value::from_i64(0),
                        Value::from_i64(4),
                        Value::from_ptr(backing.as_ptr()),
                    ],
                )
                .as_ptr(),
            )
        };
        let tuple = f.object(TypeId::TUPLE, &[first, second]);
        let failure = run(&mut f, Value::from_ptr(tuple.as_ptr()), 16).unwrap_err();
        assert!(
            matches!(failure, InterpreterError::InvalidOperand { message } if message.contains("two exclusive owners"))
        );
        for object in [first, second, Value::from_ptr(backing.as_ptr())] {
            assert!(f.state.heap.contains(object.as_ptr()));
        }
    }
}

#[test]
fn nested_list_map_drop_charges_each_owner_and_payload_before_consuming() {
    use super::super::{empty_collection::Storage, flat_map};
    let mut f = Fixture::new();
    let map = declared_map(&mut f, INT);
    let list = TypeRef::Instantiated {
        base: TypeId::LIST,
        args: [map].into(),
    };
    f.prepare_typed_drop(Value::unit(), TypeRef::Tuple([list].into()));
    let live = |f: &Fixture| {
        (
            f.state.heap.object_count(),
            f.state.heap.allocated(),
            f.state.cbgr_bridge_extents.len(),
        )
    };
    let baseline = live(&f);
    for storage in [Storage::Map, Storage::MethodMap] {
        let (owner, buckets) = storage.allocate(&mut f.state, 4).unwrap();
        let map = Value::from_ptr(owner.as_ptr());
        flat_map::insert(
            &mut f.state,
            map,
            Value::from_i64(7),
            Value::from_i64(91),
            true,
        )
        .unwrap();
        let address = super::cbgr_user_allocate(&mut f.state, VALUE_BYTES as i64, 8);
        assert!(address > 0);
        // SAFETY: the bridge registered a live, aligned Value-sized element.
        unsafe { (address as *mut Value).write(map) };
        let list = f.object(
            TypeId::LIST,
            &[
                Value::from_i64(1),
                Value::from_i64(1),
                Value::from_i64(address),
            ],
        );
        let tuple = f.object(TypeId::TUPLE, &[Value::from_ptr(list.as_ptr())]);
        let value = Value::from_ptr(tuple.as_ptr());
        let before = live(&f);
        // Tuple, List, Map each require a visit and release, plus two scalar
        // operands in the sole occupied bucket, even for ignored leaves.
        budget_error(run(&mut f, value, 7));
        assert_eq!(live(&f), before);
        assert!(f.state.heap.contains(buckets.as_ptr()));
        run(&mut f, value, 8).unwrap();
        assert_eq!(live(&f), baseline);
    }
}

// Physical record and native table coexist under the same Map<K,V> witness.
// The table stores V in a bucket, the source representation in its only field.
#[test]
fn mixed_map_representations_keep_every_nested_owner_until_the_full_drop_is_funded() {
    use super::super::{empty_collection::Storage, flat_map, list_storage::OwnedElements};
    use crate::value::Capabilities;

    fn list(f: &mut Fixture, values: &[Value]) -> Value {
        let address =
            super::cbgr_user_allocate(&mut f.state, std::mem::size_of_val(values) as i64, 8);
        assert!(address > 0);
        // SAFETY: the fresh aligned extent covers exactly these initialized Value slots.
        unsafe {
            std::ptr::copy_nonoverlapping(values.as_ptr(), address as *mut Value, values.len())
        };
        let n = Value::from_i64(values.len() as i64);
        Value::from_ptr(
            f.object(TypeId::LIST, &[n, n, Value::from_i64(address)])
                .as_ptr(),
        )
    }

    let mut f = Fixture::new();
    let texts = TypeRef::Instantiated {
        base: TypeId::LIST,
        args: [TypeRef::Concrete(TypeId::TEXT)].into(),
    };
    let map = declared_map(&mut f, texts.clone());
    let module = Arc::make_mut(&mut f.state.module);
    let name = module.intern_string("items");
    let descriptor = module.types.iter_mut().find(|ty| ty.id == RECORD).unwrap();
    descriptor.size = VALUE_BYTES as u32;
    descriptor.alignment = VALUE_BYTES as u32;
    let item = TypeRef::Generic(TypeParamId(1));
    descriptor.fields.push(FieldDescriptor {
        name,
        offset: 0,
        type_ref: item.clone(),
        declaration_type: Some(item),
        ..Default::default()
    });
    let outer_type = TypeRef::Instantiated {
        base: TypeId::LIST,
        args: [map].into(),
    };
    let outer_plan = crate::drop_plan::build(module, &outer_type).unwrap();
    let text_plan = crate::drop_plan::build(module, &texts).unwrap();
    f.prepare_typed_drop(Value::unit(), outer_type);
    let live = |f: &Fixture| {
        (
            f.state.heap.object_count(),
            f.state.heap.allocated(),
            f.state.cbgr_allocations.len(),
            f.state.cbgr_bridge_extents.len(),
        )
    };
    let baseline = live(&f);
    let mut retired = None;

    // Five owners each need a visit and release. The scalar key and all
    // three Text slots (including the vacant slot) cost one each.
    const WORK: usize = 2 * 5 + 1 + 3;
    for storage in [Storage::Map, Storage::MethodMap] {
        for (native_first, unwinding) in
            [(false, false), (true, false), (false, true), (true, true)]
        {
            let a = f.state.heap.alloc_text(b"inside source record").unwrap();
            let b = f.state.heap.alloc_text(b"inside native table").unwrap();
            let source_words = [Value::from_ptr(a.as_ptr()), Value::unit()];
            let native_words = [Value::from_ptr(b.as_ptr())];
            let left = list(&mut f, &source_words);
            let right = list(&mut f, &native_words);
            let source = f.object(RECORD, &[left]);
            let (table, buckets) = storage.allocate(&mut f.state, 4).unwrap();
            let native = Value::from_ptr(table.as_ptr());
            let key = Value::from_i64(9);
            let mut owners = [Value::from_ptr(source.as_ptr()), native];
            if native_first {
                owners.reverse();
            }
            let outer = list(&mut f, &owners);
            f.state.current_exception =
                unwinding.then(|| PendingException::Thrown(Value::from_i64(73)));

            // Give the same nested List to both representations. Neither
            // may be detached when the second claim is discovered.
            let flat_map::Insertion::Inserted(slot) =
                flat_map::insert(&mut f.state, native, key, left, true).unwrap()
            else {
                panic!("new entry")
            };
            let alias =
                flat_map::borrow_slot(&mut f.state, native, slot, Capabilities::READ_ONLY).unwrap();
            let before = live(&f);
            let error = run(&mut f, outer, 2 * WORK).unwrap_err();
            assert!(
                matches!(
                    error,
                    InterpreterError::InvalidOperand { ref message }
                        if message.contains("two exclusive owners refer to one List")
                ),
                "{error:?}"
            );
            assert_eq!(live(&f), before);
            assert_eq!(f.state.heap.read_projected_element(alias).unwrap(), left);

            // Repair just the ownership conflict, keeping the bytecode, frame,
            // table, source record and List allocations for all retries.
            let repaired = flat_map::insert(&mut f.state, native, key, right, true).unwrap();
            assert!(matches!(repaired, flat_map::Insertion::Replaced(old) if old == left));
            assert!(f.state.heap.read_projected_element(alias).is_err());
            let ticket =
                flat_map::borrow_slot(&mut f.state, native, slot, Capabilities::READ_ONLY).unwrap();
            if let Some(previous) = retired {
                assert!(f.state.heap.read_projected_element(previous).is_err());
            }
            for work in 0..WORK {
                budget_error(run(&mut f, outer, work));
                assert_eq!(live(&f), before);
                assert_eq!(f.state.heap.read_projected_element(ticket).unwrap(), right);
                assert!(f.state.heap.contains(source.as_ptr()));
                assert_eq!(source.data_slice(), &left.to_bits().to_ne_bytes());
                assert!(
                    flat_map::FlatMap::checked(&f.state, native)
                        .unwrap()
                        .occupied()
                        .eq([[key, right]])
                );
                for (value, plan, expected) in [
                    (outer, &outer_plan, owners.as_slice()),
                    (left, &text_plan, source_words.as_slice()),
                    (right, &text_plan, native_words.as_slice()),
                ] {
                    let prefix = OwnedElements::resolve(&f.state, value, plan)
                        .unwrap()
                        .unwrap();
                    assert!(prefix.values().eq(expected.iter().copied()));
                }
            }
            run(&mut f, outer, WORK).unwrap();
            assert_eq!(live(&f), baseline);
            assert!(f.state.heap.read_projected_element(ticket).is_err());
            assert!(!f.state.heap.contains(buckets.as_ptr()));
            retired = Some(ticket);
            f.state.current_exception = None;
        }
    }
}

#[test]
fn owned_list_may_not_claim_a_map_bucket_array_in_either_field_order() {
    use super::super::empty_collection::Storage;
    for map_first in [true, false] {
        let mut f = Fixture::new();
        let map = declared_map(&mut f, INT);
        let list = TypeRef::Instantiated {
            base: TypeId::LIST,
            args: [INT].into(),
        };
        let fields = if map_first { [map, list] } else { [list, map] };
        f.prepare_typed_drop(Value::unit(), TypeRef::Tuple(fields.into()));
        let (owner, buckets) = Storage::Map.allocate(&mut f.state, 4).unwrap();
        let list = f.object(
            TypeId::LIST,
            &[
                Value::from_i64(0),
                Value::from_i64(8),
                Value::from_ptr(buckets.as_ptr()),
            ],
        );
        let mut values = [
            Value::from_ptr(owner.as_ptr()),
            Value::from_ptr(list.as_ptr()),
        ];
        if !map_first {
            values.reverse();
        }
        let tuple = f.object(TypeId::TUPLE, &values);
        let error = run(&mut f, Value::from_ptr(tuple.as_ptr()), 16).unwrap_err();
        assert!(
            matches!(error, InterpreterError::Panic { message } if message.contains("hash buckets"))
        );
        for object in [&owner, &buckets, &list, &tuple] {
            assert!(f.state.heap.contains(object.as_ptr()));
        }
    }
}

#[test]
fn three_ignored_fields_charge_root_and_release_on_every_visit() {
    let mut fixture = record(INT);
    for last in [31, 42] {
        let value = triple(&mut fixture, RECORD, Value::from_i64(last));
        let frees = fixture.state.heap.stats().total_frees;
        budget_error(run(&mut fixture, value, 4));
        assert!(fixture.state.heap.contains(value.as_ptr()));
        run(&mut fixture, value, 5).unwrap();
        assert!(fixture.state.drop_plans.is_some());
        assert_eq!(fixture.state.heap.stats().total_frees, frees + 1);
        assert!(!fixture.state.heap.contains(value.as_ptr()));
    }
    fixture.state.reset();
    assert!(fixture.state.drop_plans.is_none());
}

#[test]
fn active_throw_survives_cleanup_at_a_previously_prepared_site() {
    let mut fixture = record(INT);
    let first = triple(&mut fixture, RECORD, Value::from_i64(4));
    run(&mut fixture, first, 5).unwrap();
    assert!(fixture.state.drop_plans.is_some());
    fixture.state.current_exception = Some(PendingException::Thrown(Value::from_i64(73)));
    let second = triple(&mut fixture, RECORD, Value::from_i64(5));
    budget_error(run(&mut fixture, second, 4));
    run(&mut fixture, second, 5).unwrap();
    assert!(!fixture.state.heap.contains(second.as_ptr()));
}

#[test]
fn repeated_record_drop_checks_liveness_nominal_owner_and_exact_extent() {
    let mut fixture = record(INT);
    let value = triple(&mut fixture, RECORD, Value::from_i64(3));
    run(&mut fixture, value, 5).unwrap();
    // No intervening allocation can have reused the original address.
    assert!(
        matches!(run(&mut fixture, value, 5), Err(InterpreterError::Panic { message })
        if message.contains("not a live owned object"))
    );
    for len in [2, 4] {
        let bad = fixture.object(RECORD, &[Value::from_i64(1); 4][..len]);
        let value = Value::from_ptr(bad.as_ptr());
        // At four units the full walk must diagnose the extent first. At
        // five the prepared plan can run and must give the same error.
        for work in [4, 5] {
            assert!(
                matches!(run(&mut fixture, value, work), Err(InterpreterError::Panic { message })
                if message == "typed destruction payload extent does not match its declaration")
            );
            assert!(fixture.state.heap.contains(bad.as_ptr()));
        }
    }
    let other = triple(&mut fixture, TypeId::TUPLE, Value::from_i64(3));
    assert!(
        matches!(run(&mut fixture, other, 5), Err(InterpreterError::Panic { message })
        if message.contains("nominal owner mismatch"))
    );
    assert!(fixture.state.heap.contains(other.as_ptr()));
}

#[test]
fn vacant_record_charges_only_the_root_even_after_a_live_record() {
    let mut fixture = record(INT);
    let value = triple(&mut fixture, RECORD, Value::from_i64(3));
    run(&mut fixture, value, 5).unwrap();
    let frees = fixture.state.heap.stats().total_frees;
    budget_error(run(&mut fixture, Value::unit(), 0));
    run(&mut fixture, Value::unit(), 1).unwrap();
    run(&mut fixture, Value::unit(), 5).unwrap();
    assert_eq!(fixture.state.heap.stats().total_frees, frees);
}

// The third field now owns a nested allocation. Both its visit and its
// release must be accounted for before consuming either owner.
fn check_nested(fixture: &mut Fixture, owner: TypeId) {
    let child = fixture.object(TypeId::TUPLE, &[Value::from_i64(3)]);
    let value = triple(fixture, owner, Value::from_ptr(child.as_ptr()));
    let frees = fixture.state.heap.stats().total_frees;
    budget_error(run(fixture, value, 6));
    assert!(fixture.state.heap.contains(value.as_ptr()));
    assert!(fixture.state.heap.contains(child.as_ptr()));
    run(fixture, value, 7).unwrap();
    assert!(!fixture.state.heap.contains(value.as_ptr()));
    assert!(!fixture.state.heap.contains(child.as_ptr()));
    assert_eq!(fixture.state.heap.stats().total_frees, frees + 2);
}

#[test]
fn same_type_id_and_pc_in_a_different_image_use_the_new_field_declaration() {
    let mut fixture = record(INT);
    let value = triple(&mut fixture, RECORD, Value::from_i64(3));
    run(&mut fixture, value, 5).unwrap();
    let next = record(TypeRef::Tuple(vec![INT]));
    assert_eq!(fixture.state.module.bytecode, next.state.module.bytecode);
    // The old module remains live. A live owner alone is insufficient.
    let original = Arc::clone(&fixture.state.module);
    fixture.state.module = Arc::clone(&next.state.module);
    check_nested(&mut fixture, RECORD);
    fixture.state.module = original;
    let value = triple(&mut fixture, RECORD, Value::from_i64(4));
    run(&mut fixture, value, 5).unwrap();
}

#[test]
fn same_site_and_record_owner_require_the_current_concrete_witness() {
    let applied = |argument| TypeRef::Instantiated {
        base: RECORD,
        args: vec![argument],
    };
    let first = applied(INT);
    let mut fixture = prepare_generic_drop(Value::unit(), Some(first), 5);
    fixture.state.current_exception = None;
    // The function parameter and the record parameter are different binders.
    let id = TypeParamId(11);
    declare_record(&mut fixture, TypeRef::Generic(id));
    let record = &mut Arc::make_mut(&mut fixture.state.module).types[0];
    record.type_params.push(TypeParamDescriptor {
        id,
        ..Default::default()
    });
    record.size = 0;
    let value = triple(&mut fixture, RECORD, Value::from_i64(3));
    run(&mut fixture, value, 5).unwrap();
    assert!(fixture.state.drop_plans.is_some());
    fixture.state.call_stack.clear_current_generic_witnesses();
    assert!(matches!(
        run(&mut fixture, Value::unit(), 5),
        Err(InterpreterError::InvalidOperand { message })
            if message.contains("unresolved declaration witnesses")
    ));
    fixture
        .state
        .call_stack
        .set_generic_witnesses(Box::new([applied(TypeRef::Tuple(vec![INT]))]));
    check_nested(&mut fixture, RECORD);
}

#[test]
fn repeated_nested_cleanup_borrows_the_plan_but_never_the_owner_or_budget() {
    let mut fixture = record(TypeRef::Tuple(vec![INT]));
    let key = TypeRef::Concrete(RECORD);
    check_nested(&mut fixture, RECORD);
    let lookup = |f: &Fixture| {
        f.state
            .drop_plans
            .as_deref()
            .unwrap()
            .find(&f.state.module, &key)
    };
    let first = lookup(&fixture).unwrap();
    assert!(first.flat.is_none());
    check_nested(&mut fixture, RECORD);
    let again = lookup(&fixture).unwrap();
    assert!(std::ptr::eq(&*first, &*again));

    // A module with the same bytecode and ID may have changed its layout.
    // Even an Arc with a single strong owner detaches the weak cache key.
    let record = &mut Arc::make_mut(&mut fixture.state.module).types[0];
    record.fields[2].declaration_type = Some(INT);
    record.fields[2].type_ref = INT;
    assert!(lookup(&fixture).is_none());
    let value = triple(&mut fixture, RECORD, Value::from_i64(17));
    run(&mut fixture, value, 5).unwrap();
    assert!(lookup(&fixture).unwrap().flat.is_some());
    assert!(first.flat.is_none());
}

#[test]
fn plan_retention_bounds_include_empty_variants_and_witness_width() {
    use super::super::flat_drop::Prepared;
    use crate::drop_plan::DropPlan;
    let mut prepared = Prepared {
        ty: TypeRef::Concrete(RECORD),
        plan: DropPlan::Sum {
            owner: RECORD,
            variants: (0..65).map(|n| (n, Default::default())).collect(),
        },
        flat: None,
    };
    assert!(!prepared.reusable());
    prepared.plan = DropPlan::Record {
        owner: RECORD,
        standard_record: None,
        owner_args: Default::default(),
        fields: [DropPlan::Ignore].into_iter().collect(),
    };
    assert!(prepared.reusable());
    prepared.ty = TypeRef::Instantiated {
        base: RECORD,
        args: vec![INT; 9],
    };
    assert!(!prepared.reusable());
    prepared.ty = TypeRef::Generic(TypeParamId(0));
    assert!(!prepared.reusable());
}

fn borrowed(inner: TypeRef) -> TypeRef {
    TypeRef::reference(inner, Mutability::Immutable, CbgrTier::Tier0)
}

#[test]
fn composite_sum_reuses_the_declaration_and_rechecks_the_active_arm() {
    let mut f = Fixture::new();
    let module = Arc::make_mut(&mut f.state.module);
    let parameter = TypeParamId(12);
    let mut choice = TypeDescriptor {
        id: RECORD,
        name: module.intern_string("Choice"),
        kind: TypeKind::Sum,
        ..Default::default()
    };
    choice.type_params.push(TypeParamDescriptor {
        id: parameter,
        ..Default::default()
    });
    choice.variants.push(VariantDescriptor {
        tag: 7,
        name: module.intern_string("Absent"),
        ..Default::default()
    });
    let mut present = VariantDescriptor {
        tag: 19,
        name: module.intern_string("Present"),
        kind: VariantKind::Tuple,
        arity: 1,
        ..Default::default()
    };
    present.fields.push(FieldDescriptor {
        type_ref: TypeRef::Generic(parameter),
        declaration_type: Some(TypeRef::Generic(parameter)),
        ..Default::default()
    });
    choice.variants.push(present);
    module.types.push(choice);
    let applied = |reference| TypeRef::Instantiated {
        base: RECORD,
        args: [TypeRef::Tuple([reference, INT].into())].into(),
    };
    let key = applied(borrowed(INT));
    f.prepare_typed_drop(Value::unit(), key.clone());
    let lookup =
        |f: &Fixture, ty: &TypeRef| f.state.drop_plans.as_deref()?.find(&f.state.module, ty);
    let vacant = f.state.heap.alloc_variant(RECORD, 7, 0).unwrap();
    run(&mut f, Value::from_ptr(vacant.as_ptr()), 2).unwrap();
    let first = lookup(&f, &key).unwrap();
    assert!(first.flat.is_none());
    for other in [
        borrowed(TypeRef::Concrete(TypeId::BOOL)),
        TypeRef::reference(INT, Mutability::Mutable, CbgrTier::Tier0),
        TypeRef::reference(INT, Mutability::Immutable, CbgrTier::Tier2),
    ] {
        assert!(lookup(&f, &applied(other)).is_none());
    }
    // Neither an unknown tag nor a truncated payload can borrow the decision
    // for the previously active zero-field arm, even on the same instruction.
    for (tag, why) in [(8, "tag is not declared"), (19, "payload extent")] {
        let object = f.state.heap.alloc_variant(RECORD, tag, 0).unwrap();
        let value = Value::from_ptr(object.as_ptr());
        assert!(matches!(run(&mut f, value, 8),
            Err(InterpreterError::Panic { message }) if message.contains(why)));
        assert!(f.state.heap.contains(object.as_ptr()));
    }
    let last = f.state.heap.alloc_variant(RECORD, 7, 0).unwrap();
    let value = Value::from_ptr(last.as_ptr());
    budget_error(run(&mut f, value, 1));
    run(&mut f, value, 2).unwrap();
    assert!(!f.state.heap.contains(last.as_ptr()));
    assert!(std::ptr::eq(&*first, &*lookup(&f, &key).unwrap()));
}

#[test]
fn composite_keys_count_all_descendants_and_never_hide_fallible_operands() {
    use super::super::flat_drop::simple;
    let key = |inner| TypeRef::Tuple([borrowed(inner), INT].into());
    // One reference, the second field and a tuple of five fields use all
    // eight descendant positions. One more sibling must use the full path.
    assert!(simple(&key(TypeRef::Tuple([INT; 5].into()))));
    assert!(!simple(&key(TypeRef::Tuple([INT; 6].into()))));
    let mut chain = INT;
    for _ in 0..8 {
        chain = borrowed(chain);
    }
    assert!(simple(&chain));
    assert!(!simple(&borrowed(chain)));
    for hidden in [
        TypeRef::Generic(TypeParamId(3)),
        TypeRef::RecordFieldProjection {
            owner: RECORD,
            ordinal: 0,
        },
        TypeRef::Instantiated {
            base: TypeId::ARRAY,
            args: [INT, INT].into(),
        },
    ] {
        assert!(!simple(&key(hidden)));
    }
}

#[test]
fn unique_composite_witnesses_cannot_evict_a_direct_plan_or_hide_a_projection() {
    let direct = TypeRef::Tuple([INT].into());
    let mut f = prepare_generic_drop(Value::unit(), Some(direct.clone()), 1);
    let lookup =
        |f: &Fixture, key: &TypeRef| f.state.drop_plans.as_deref()?.find(&f.state.module, key);
    let visit = |f: &mut Fixture, key| {
        f.state.call_stack.set_generic_witnesses(Box::new([key]));
        run(f, Value::unit(), 1)
    };
    run(&mut f, Value::unit(), 1).unwrap();
    let original = lookup(&f, &direct).unwrap();
    let distinct = |ordinal: usize| {
        TypeRef::Tuple(
            std::iter::once(borrowed(INT))
                .chain((0..5).map(|bit| {
                    if ordinal & (1 << bit) == 0 {
                        INT
                    } else {
                        TypeRef::Concrete(TypeId::BOOL)
                    }
                }))
                .collect(),
        )
    };
    for ordinal in 0..32 {
        visit(&mut f, distinct(ordinal)).unwrap();
    }
    for ordinal in 0..32 {
        assert_eq!(lookup(&f, &distinct(ordinal)).is_some(), ordinal >= 28);
    }
    let hidden = TypeRef::RecordFieldProjection {
        owner: RECORD,
        ordinal: 0,
    };
    let invalid = TypeRef::Tuple([borrowed(hidden)].into());
    assert!(matches!(visit(&mut f, invalid),
        Err(InterpreterError::InvalidBytecode { message, .. })
        if message.contains("requires its receiver witness")));
    assert!(std::ptr::eq(&*original, &*lookup(&f, &direct).unwrap()));
    let retained = lookup(&f, &distinct(31)).unwrap();
    let old_image = Arc::clone(&f.state.module);
    Arc::make_mut(&mut f.state.module).name = "different".into();
    assert!(lookup(&f, &distinct(31)).is_none());
    visit(&mut f, distinct(31)).unwrap();
    assert!(!std::ptr::eq(
        &*retained,
        &*lookup(&f, &distinct(31)).unwrap()
    ));
    f.state.module = old_image;
    assert!(lookup(&f, &direct).is_none());
}

#[test]
fn heap_and_shared_slots_link_the_issuing_plan_but_recheck_each_owner() {
    use super::super::mem_extended::handle_mem_extended;
    use crate::instruction::{HeapSlotAction as Action, Instruction};
    for shared in [false, true] {
        let mut f = Fixture::new();
        let key = TypeRef::Concrete(RECORD);
        declare_record(&mut f, TypeRef::Concrete(TypeId::TEXT));
        let module = Arc::make_mut(&mut f.state.module);
        let actions = if shared {
            [Action::SharedInit(Reg(1)), Action::SharedDrop, Action::Drop]
        } else {
            [Action::Init(Reg(1)), Action::Drop, Action::SharedDrop]
        };
        let [init, dispose, wrong_owner] = actions.map(|action| {
            let pc = module.bytecode.len() as u32 + 1;
            crate::bytecode::encode_instruction(
                &Instruction::HeapSlot {
                    dst: Reg(2),
                    address: Reg(0),
                    action,
                    type_ref: key.clone(),
                },
                &mut module.bytecode,
            );
            pc
        });
        module.functions[0].bytecode_length = module.bytecode.len() as u32;
        let invoke = |f: &mut Fixture, pc| {
            f.state.set_pc(pc);
            handle_mem_extended(&mut f.state)
                .map(|result| assert!(matches!(result, DispatchResult::Continue)))
        };
        let lookup = |f: &Fixture| f.state.drop_plans.as_deref()?.find(&f.state.module, &key);
        let mut held = None;
        for _ in 0..2 {
            let address = super::cbgr_user_allocate(&mut f.state, (3 * VALUE_BYTES) as i64, 8);
            assert!(address > 0);
            f.allocations.push(address);
            let word = f.state.heap.alloc_text(b"owned by this slot").unwrap();
            let payload = triple(&mut f, RECORD, Value::from_ptr(word.as_ptr()));
            f.state.set_reg(Reg(0), Value::from_i64(address));
            f.state.set_reg(Reg(1), payload);
            invoke(&mut f, init).unwrap();
            f.state.set_reg(Reg(1), Value::unit());
            f.state.set_reg(Reg(2), Value::from_i64(17));
            let frees = f.state.heap.stats().total_frees;
            assert!(matches!(
                invoke(&mut f, wrong_owner), Err(InterpreterError::InvalidOperand { message })
                    if message.contains("cannot exchange allocation identities")
            ));
            f.state.config.typed_copy_limits.max_work = 4;
            budget_error(invoke(&mut f, dispose));
            let current = lookup(&f).unwrap();
            let first = held.get_or_insert_with(|| current.clone());
            assert!(std::ptr::eq(&**first, &*current));
            // Same opcode and TypeId in another image, different declaration.
            let original = Arc::clone(&f.state.module);
            let changed = Arc::make_mut(&mut f.state.module);
            changed
                .types
                .iter_mut()
                .find(|t| t.id == RECORD)
                .unwrap()
                .fields[2]
                .declaration_type = None;
            f.state.config.typed_copy_limits.max_work = 5;
            assert!(lookup(&f).is_none());
            assert!(matches!(
                invoke(&mut f, dispose), Err(InterpreterError::InvalidOperand { message })
                    if message.contains("lacks declaration evidence")
            ));
            assert_eq!(f.state.heap.stats().total_frees, frees);
            assert_eq!(f.state.get_reg(Reg(2)).try_as_i64(), Some(17));
            assert!(f.state.heap.contains(word.as_ptr()));
            f.state.module = original;
            invoke(&mut f, dispose).unwrap();
            assert!(f.state.get_reg(Reg(2)).is_unit());
            assert!(!f.state.heap.contains(payload.as_ptr()));
            assert!(!f.state.heap.contains(word.as_ptr()));
            assert!(std::ptr::eq(&**first, &*lookup(&f).unwrap()));
            assert!(matches!(
                invoke(&mut f, dispose), Err(InterpreterError::InvalidOperand { message })
                    if message.contains("already transferred")
            ));
        }
    }
}

#[test]
fn cell_and_packet_cleanup_reuse_exact_typed_plans_without_sharing_permissions() {
    use super::super::{exceptions, wrapper_runtime};
    use crate::interpreter::heap::OwnedPayload;
    let mut f = Fixture::new();
    declare_record(&mut f, INT);
    let ty = TypeRef::Concrete(RECORD);
    let lookup = |f: &Fixture| f.state.drop_plans.as_deref()?.find(&f.state.module, &ty);
    let payload = triple(&mut f, RECORD, Value::from_i64(3));
    let cell =
        wrapper_runtime::allocate_heap_cell(&mut f.state, payload, Some(std::slice::from_ref(&ty)))
            .unwrap();
    let address = cell.as_ptr::<Value>() as usize;
    f.state.set_reg(Reg(0), cell);
    f.state.config.typed_copy_limits.max_work = 4;
    f.state.set_pc(0);
    budget_error(super::handle_drop_ref(&mut f.state).map(|_| ()));
    assert!(f.state.heap.contains(payload.as_ptr()));
    assert_eq!(f.state.get_reg(Reg(0)), cell);
    assert_eq!(f.state.heap_cell_elements.get(&address), Some(&ty));
    let held = lookup(&f).unwrap();
    f.state.config.typed_copy_limits.max_work = 5;
    f.drop_register();
    assert!(!f.state.heap.contains(payload.as_ptr()));
    assert!(!f.state.heap_cell_elements.contains_key(&address));
    assert!(f.state.get_reg(Reg(0)).is_unit());

    let value = triple(&mut f, RECORD, Value::from_i64(4));
    let packet = exceptions::own_payload(
        &mut f.state,
        OwnedPayload {
            value,
            declaration: ty.clone(),
        },
    )
    .unwrap();
    f.state.config.typed_copy_limits.max_work = 4;
    budget_error(exceptions::discard_payload(&mut f.state, packet));
    assert_eq!(
        f.state.heap.borrow_owned_packet(packet).unwrap(),
        (value, &ty)
    );
    f.state.config.typed_copy_limits.max_work = 5;
    exceptions::discard_payload(&mut f.state, packet).unwrap();
    assert!(!f.state.heap.contains(value.as_ptr()));
    assert!(exceptions::discard_payload(&mut f.state, packet).is_err());
    assert!(std::ptr::eq(&*held, &*lookup(&f).unwrap()));
}

#[test]
fn warm_generic_site_checks_projection_and_survives_plan_eviction() {
    let key = TypeRef::Concrete(RECORD);
    let mut f = prepare_generic_drop(Value::unit(), Some(key.clone()), 5);
    declare_record(&mut f, INT);
    let first = triple(&mut f, RECORD, Value::from_i64(3));
    run(&mut f, first, 5).unwrap();
    let lookup = |f: &Fixture| {
        f.state
            .drop_plans
            .as_deref()
            .unwrap()
            .find(&f.state.module, &key)
    };
    let held = lookup(&f).unwrap();

    // A new witness supplied by the same generic frame still needs its
    // receiver before the VM may consume the operand, even for Unit.
    let projection = TypeRef::RecordFieldProjection {
        owner: RECORD,
        ordinal: 0,
    };
    f.state
        .call_stack
        .set_generic_witnesses(Box::new([TypeRef::Tuple(vec![projection])]));
    assert!(matches!(
        run(&mut f, Value::unit(), 5),
        Err(InterpreterError::InvalidBytecode { message, .. })
        if message.contains("requires its receiver witness")
    ));
    assert!(std::ptr::eq(&*held, &*lookup(&f).unwrap()));

    // Replace the whole 16-slot ring. Keep the first declaration live as
    // a nested destructor would, while never mutating the module.
    for ordinal in 0..16 {
        let args = (0..4)
            .map(|bit| {
                if ordinal & (1 << bit) == 0 {
                    INT
                } else {
                    TypeRef::Concrete(TypeId::BOOL)
                }
            })
            .collect();
        f.state
            .call_stack
            .set_generic_witnesses(Box::new([TypeRef::Tuple(args)]));
        run(&mut f, Value::unit(), 1).unwrap();
    }
    assert!(lookup(&f).is_none());
    assert_eq!(held.ty, key);
    assert!(
        matches!(&held.plan, crate::drop_plan::DropPlan::Record { owner, .. } if *owner == RECORD)
    );
    f.state
        .call_stack
        .set_generic_witnesses(Box::new([key.clone()]));
    let next = triple(&mut f, RECORD, Value::from_i64(4));
    budget_error(run(&mut f, next, 4));
    run(&mut f, next, 5).unwrap();
    assert!(!std::ptr::eq(&*held, &*lookup(&f).unwrap()));
}
