//! Declaration identity, ownership and exact work accounting for both destruction walks.
use super::{
    CleanupPlan, DropStack, DropWork, InterpreterError, InterpreterState, Value, WorkPlan,
    drop_variant, execute_typed_drop, push_drop_work, validate_typed_drop,
};
use crate::{TypeId, TypeRef, VbcModule};
use std::sync::Arc;

fn choice() -> CleanupPlan {
    let item = CleanupPlan::Record {
        owner: TypeId::TUPLE,
        standard_record: None,
        owner_args: Default::default(),
        fields: [CleanupPlan::Ignore, CleanupPlan::Text]
            .into_iter()
            .collect(),
    };
    CleanupPlan::Sum {
        owner: TypeId::TUPLE,
        variants: [
            (90, [CleanupPlan::Ignore].into_iter().collect()),
            (13, [item].into_iter().collect()),
        ]
        .into_iter()
        .collect(),
    }
}

#[test]
fn borrowed_fields_keep_declaration_identity_and_do_not_spill_a_single_child() {
    let sequence = CleanupPlan::SequenceStorage {
        fixed_length: None,
        element_type: TypeRef::Concrete(TypeId::TUPLE),
        element: verum_common::Heap::new(choice()),
    };
    let CleanupPlan::SequenceStorage { element, .. } = &sequence else {
        unreachable!()
    };
    let CleanupPlan::Sum { variants, .. } = &**element else {
        unreachable!()
    };
    let parent =
        WorkPlan::Borrowed(&sequence).element(std::borrow::Cow::Borrowed(element.as_ref()));
    let selected = &variants[1].1;
    let index = drop_variant(variants.as_slice(), 13).unwrap();
    assert_eq!(index, 1);
    assert_eq!(drop_variant(variants.as_slice(), 90).unwrap(), 0);
    assert!(matches!(drop_variant(variants.as_slice(), 1), Err(InterpreterError::Panic { .. })));
    let mut work = DropStack::new();
    let mut budget = 2;
    for binding in [parent.clone(), parent.child(index, 0)] {
        push_drop_work(
            &mut work,
            DropWork::Value(Value::unit(), binding),
            &mut budget,
        )
        .unwrap();
    }
    assert_eq!(budget, 0);
    assert!(!work.spilled());
    let Some(DropWork::Value(_, item)) = work.pop() else {
        unreachable!()
    };
    assert!(std::ptr::eq(item.plan(), &selected[0]));
}

#[test]
fn generated_descendants_outlive_handles_and_share_their_original_declaration() {
    let (left, right, sibling) = {
        let root = WorkPlan::generated(choice());
        let clone = root.clone();
        let CleanupPlan::Sum { variants, .. } = root.plan() else {
            unreachable!()
        };
        let branch = drop_variant(variants.as_slice(), 13).unwrap();
        let record = root.child(branch, 0);
        (
            record.child(0, 1),
            clone.child(branch, 0).child(0, 1),
            record.child(0, 0),
        )
    };
    assert!(matches!(left.plan(), CleanupPlan::Text));
    assert!(matches!(sibling.plan(), CleanupPlan::Ignore));
    assert!(std::ptr::eq(left.plan(), right.plan()));
}

#[test]
fn empty_walk_still_charges_the_root_in_validation_and_execution() {
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("cleanup".into())));
    for (value, plan) in [
        (Value::from_i64(2), CleanupPlan::Ignore),
        (Value::unit(), choice()),
    ] {
        state.config.typed_copy_limits.max_work = 0;
        for rejected in [
            validate_typed_drop(&state, value, &plan),
            execute_typed_drop(&mut state, value, &plan),
        ] {
            assert!(matches!(
                rejected, Err(InterpreterError::InvalidOperand { message })
                    if message.contains("runtime work budget")
            ));
        }
        state.config.typed_copy_limits.max_work = 1;
        validate_typed_drop(&state, value, &plan).unwrap();
        execute_typed_drop(&mut state, value, &plan).unwrap();
    }
}

#[test]
fn reused_sum_plan_selects_the_live_tag_and_refuses_a_changed_payload() {
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("sum".into())));
    let plan = choice();
    let make = |state: &mut InterpreterState, tag, count| {
        let object = state.heap.alloc_variant(TypeId::TUPLE, tag, count).unwrap();
        if count == 1 {
            // SAFETY: the fresh variant includes its 8-byte tag/count
            // prefix and exactly one Value. It has not escaped.
            unsafe {
                object
                    .data_ptr()
                    .add(8)
                    .cast::<Value>()
                    .write_unaligned(Value::from_i64(25));
            }
        }
        Value::from_ptr(object.as_ptr())
    };
    let first = make(&mut state, 90, 1);
    state.config.typed_copy_limits.max_work = 2;
    assert!(matches!(
        validate_typed_drop(&state, first, &plan),
        Err(InterpreterError::InvalidOperand { message })
            if message == "typed destruction exceeds its runtime work budget"
    ));
    assert!(state.heap.contains(first.as_ptr()));
    state.config.typed_copy_limits.max_work = 3;
    validate_typed_drop(&state, first, &plan).unwrap();
    execute_typed_drop(&mut state, first, &plan).unwrap();
    assert!(!state.heap.contains(first.as_ptr()));

    for (tag, count, refusal) in [
        (1, 1, "sum tag is not declared"),
        (90, 0, "payload extent does not match"),
        // Same arity, different branch. An integer is a valid ignored
        // word for tag 90 but cannot own the nested record of tag 13.
        (13, 1, "value is not an owned object"),
    ] {
        let value = make(&mut state, tag, count);
        let before = state.heap.stats().total_frees;
        assert!(matches!(
            validate_typed_drop(&state, value, &plan),
            Err(InterpreterError::Panic { message }) if message.contains(refusal)
        ));
        assert!(state.heap.contains(value.as_ptr()));
        assert_eq!(state.heap.stats().total_frees, before);
    }
}

#[test]
fn queued_generated_elements_hold_one_cursor_independent_of_depth() {
    use std::mem::size_of;
    assert!(size_of::<super::owned_plan::OwnedPlan>() <= 2 * size_of::<usize>());
    let mut plan = choice();
    for _ in 0..32 {
        plan = CleanupPlan::SequenceStorage {
            fixed_length: None,
            element_type: TypeRef::Concrete(TypeId::TUPLE),
            element: verum_common::Heap::new(plan),
        };
    }
    let mut cursor = WorkPlan::generated(plan);
    for _ in 0..32 {
        cursor = cursor.child(0, 0);
    }
    let selected = cursor.child(1, 0).child(0, 1);
    let mut queued = verum_common::List::new();
    for _ in 0..1024 {
        queued.push(selected.clone());
    }
    drop(cursor);
    drop(selected);
    let last = queued.pop().unwrap();
    assert!(matches!(last.plan(), CleanupPlan::Text));
    for element in queued {
        assert!(std::ptr::eq(last.plan(), element.plan()));
    }
}

#[test]
fn split_drop_stages_one_reverse_walk_before_detaching_the_list() {
    use super::super::{list_storage, text_storage};
    use crate::value::Capabilities;

    let mut state = InterpreterState::new(Arc::new(VbcModule::new("split_drop".into())));
    let source = state.heap.alloc_text(b"first long//last long").unwrap();
    let value = text_storage::split_checked(
        &mut state,
        Value::from_ptr(source.as_ptr()),
        Value::from_small_string("/").unwrap(),
    ).unwrap();
    // Only a native List without a declared destructor takes this path.
    let declared = TypeRef::Instantiated {
        base: TypeId::LIST,
        args: [TypeRef::Concrete(TypeId::TEXT)].into(),
    };
    let plan = crate::drop_plan::build(&state.module, &declared).unwrap();
    assert!(matches!(&plan, CleanupPlan::SequenceStorage { element, .. }
        if matches!(&**element, CleanupPlan::Text)));
    let fields = state.list_elements(value).unwrap();
    assert_eq!(fields.len(), 3);
    let ticket = state.heap.project_object_field(
        value.as_ptr::<u8>().addr(), 0, Capabilities::READ_ONLY,
    ).unwrap();
    let mut place = super::super::cbgr_helpers::resolve_receiver_place(&state, value).unwrap();
    place.capabilities = Capabilities::READ_ONLY;
    let element = list_storage::project_element(&mut state, &place, 2).unwrap().unwrap();
    let before = state.heap.stats().total_frees;
    let intact = |state: &InterpreterState| {
        assert_eq!(state.list_elements(value).unwrap(), fields);
        assert!(state.heap.thin_ref(ticket).is_ok());
        assert_eq!(state.heap.read_projected_element(element).unwrap().to_bits(), fields[2].to_bits());
        assert_eq!(state.heap.stats().total_frees, before);
    };

    // Only the validation pass is normally called with insufficient work.
    // Also exercise the independent execution guard before any detachment.
    let required = 1 + fields.len() + 1;
    state.config.typed_copy_limits.max_work = required - 1;
    for rejected in [
        validate_typed_drop(&state, value, &plan),
        execute_typed_drop(&mut state, value, &plan),
    ] {
        assert!(matches!(rejected, Err(InterpreterError::InvalidOperand { message })
            if message.contains("runtime work budget")));
    }
    intact(&state);

    // Preflight keeps the checked slots borrowed. Staging even these three
    // words would spill the two-entry workspace. Execution still owns its
    // separate queue for detachment, callbacks and exceptional cleanup.
    let list = list_storage::OwnedElements::resolve(&state, value, &plan).unwrap().unwrap();
    let mut validation = DropStack::new();
    let mut left = required - 1;
    super::validate_list_elements(
        &state, &mut validation, &mut left, &WorkPlan::Borrowed(&plan), list,
    ).unwrap();
    assert_eq!(left, 0);
    assert!(validation.is_empty() && !validation.spilled());
    intact(&state);

    // Even a refusal after staging every owning word cannot consume the owner.
    let mut work = DropStack::new();
    let mut budget = required - 1;
    let refused = list_storage::take_owned_elements(&mut state, value, &plan, |gen_id, list| {
        super::queue_list_drop(
            &mut work, &mut budget, &WorkPlan::Borrowed(&plan), value, gen_id, list,
        )?;
        Err(InterpreterError::InvalidOperand { message: "after staging".into() })
    });
    assert!(matches!(refused, Err(InterpreterError::InvalidOperand { message })
        if message == "after staging"));
    assert_eq!(budget, 0);
    assert!(!work.spilled());
    let Some(DropWork::TextBatch(mut words)) = work.pop() else { unreachable!() };
    assert!(!words.spilled());
    assert_eq!(words.pop().unwrap().to_bits(), fields[2].to_bits());
    assert_eq!(words.pop().unwrap().to_bits(), fields[0].to_bits());
    assert!(words.is_empty());
    assert!(matches!(work.pop(), Some(DropWork::Free { owner, .. }) if owner == value));
    assert!(work.is_empty());
    intact(&state);

    state.config.typed_copy_limits.max_work = required;
    validate_typed_drop(&state, value, &plan).unwrap();
    execute_typed_drop(&mut state, value, &plan).unwrap();
    assert!(state.heap.thin_ref(ticket).is_err());
    assert!(state.heap.read_projected_element(element).is_err());
    assert!(!state.heap.contains(value.as_ptr()));
    for field in [fields[0], fields[2]] {
        assert!(!state.heap.contains(field.as_ptr()));
    }
    assert!(state.heap.contains(source.as_ptr()));
    // A second split can reuse the former descriptor or field slots.
    // Its own live element cannot revalidate a retired ticket.
    let next = text_storage::split_checked(
        &mut state,
        Value::from_ptr(source.as_ptr()),
        Value::from_small_string("/").unwrap(),
    ).unwrap();
    let next_place = super::super::cbgr_helpers::resolve_receiver_place(&state, next).unwrap();
    let live = list_storage::project_element(&mut state, &next_place, 2).unwrap().unwrap();
    assert!(state.heap.read_projected_element(live).is_ok());
    assert!(state.heap.read_projected_element(element).is_err());
    assert!(state.heap.thin_ref(ticket).is_err());
}

#[test]
fn split_drop_only_stages_non_inline_text_and_charges_the_complete_prefix() {
    use super::super::{list_storage, text_storage};
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("split_batch".into())));
    let plan = crate::drop_plan::build(&state.module, &TypeRef::Instantiated {
        base: TypeId::LIST,
        args: [TypeRef::Concrete(TypeId::TEXT)].into(),
    }).unwrap();
    for (prefix, heap_count) in [
        ("a/b/c/d/e/f/g/h/i/j/k/l/m/n/o/p///", 0),
        ("long first/b/c/long middle///long third/long last", 4),
    ] {
        let source = state.heap.alloc_text(prefix.as_bytes()).unwrap();
        let list = text_storage::split_checked(
            &mut state, Value::from_ptr(source.as_ptr()), Value::from_small_string("/").unwrap(),
        ).unwrap();
        let fields = state.list_elements(list).unwrap();
        let mut work = DropStack::new();
        let mut budget = fields.len() + 1;
        let refused = list_storage::take_owned_elements(&mut state, list, &plan, |generation, words| {
            super::queue_list_drop(
                &mut work, &mut budget, &WorkPlan::Borrowed(&plan), list, generation, words,
            )?;
            Err(InterpreterError::InvalidOperand { message: "inspect staged batch".into() })
        });
        assert!(matches!(refused, Err(InterpreterError::InvalidOperand { message })
            if message == "inspect staged batch"));
        assert_eq!(budget, 0);
        assert!(!work.spilled());
        if heap_count != 0 {
            let Some(DropWork::TextBatch(words)) = work.pop() else { unreachable!() };
            assert_eq!(words.len(), heap_count);
            assert!(words.spilled());
            assert!(words.iter().eq(fields.iter().filter(|word| !word.is_small_string())));
        }
        assert!(matches!(work.pop(), Some(DropWork::Free { owner, .. }) if owner == list));
        assert!(work.is_empty());
        assert_eq!(state.list_elements(list).unwrap(), fields);
        state.config.typed_copy_limits.max_work = fields.len() + 2;
        validate_typed_drop(&state, list, &plan).unwrap();
        execute_typed_drop(&mut state, list, &plan).unwrap();
        for field in fields.iter().filter(|word| !word.is_small_string()) {
            assert!(!state.heap.contains(field.as_ptr()));
        }
        assert!(!state.heap.contains(list.as_ptr()));
        assert!(state.heap.contains(source.as_ptr()));
    }
}

#[test]
fn text_sequence_validation_charges_the_prefix_before_visiting_it_backwards() {
    use super::super::{cbgr_helpers, list_storage, text_storage};

    let mut state = InterpreterState::new(Arc::new(VbcModule::new("text_preflight".into())));
    let list = text_storage::split_checked(
        &mut state, Value::from_small_string("a/b/c").unwrap(), Value::from_small_string("/").unwrap(),
    ).unwrap();
    let plan = crate::drop_plan::build(&state.module, &TypeRef::Instantiated {
        base: TypeId::LIST,
        args: [TypeRef::Concrete(TypeId::TEXT)].into(),
    }).unwrap();
    let place = cbgr_helpers::resolve_receiver_place(&state, list).unwrap();
    // Two distinct invalid Text words expose reversed validation order.
    let wrong = Value::from_i64(17);
    list_storage::set_index(&mut state, &place, Value::from_i64(0), wrong).unwrap();
    list_storage::set_index(&mut state, &place, Value::from_i64(2), list).unwrap();
    let before = state.list_elements(list).unwrap();
    let required = before.len() + 2;
    state.config.typed_copy_limits.max_work = required - 1;
    assert!(matches!(validate_typed_drop(&state, list, &plan),
        Err(InterpreterError::InvalidOperand { message }) if message.contains("runtime work budget")));
    state.config.typed_copy_limits.max_work = required;
    assert!(matches!(validate_typed_drop(&state, list, &plan),
        Err(InterpreterError::InvalidOperand { message }) if message.contains("complete declared record")));
    assert_eq!(state.list_elements(list).unwrap(), before);
    list_storage::set_index(&mut state, &place, Value::from_i64(2), Value::unit()).unwrap();
    assert!(matches!(validate_typed_drop(&state, list, &plan),
        Err(InterpreterError::InvalidOperand { message }) if message.contains("live record allocation")));
}

fn split_text_plan(state: &InterpreterState) -> CleanupPlan {
    crate::drop_plan::build(
        &state.module,
        &TypeRef::Instantiated {
            base: TypeId::LIST,
            args: [TypeRef::Concrete(TypeId::TEXT)].into(),
        },
    )
    .unwrap()
}

fn split_list_fields(state: &InterpreterState, list: Value) -> *mut Value {
    let descriptor = state.heap.backing_view(list.as_ptr());
    assert_eq!(descriptor.owner, Some(list.as_ptr()));
    assert_eq!(descriptor.payload_size, Some(3 * size_of::<Value>()));
    descriptor.data.cast()
}

fn split_backing(state: &InterpreterState, list: Value) -> Value {
    let fields = split_list_fields(state, list);
    // SAFETY: the live, exact three-word descriptor came from Text.split.
    let buffer = unsafe { fields.add(2).read_unaligned() };
    assert!(buffer.is_regular_ptr() && state.heap.contains(buffer.as_ptr()));
    buffer
}

#[test]
fn split_typed_drop_releases_backing_across_calls() {
    use super::super::text_storage;
    use crate::value::Capabilities;

    let mut state = InterpreterState::new(Arc::new(VbcModule::new("split_return".into())));
    let plan = split_text_plan(&state);
    let source = state
        .heap
        .alloc_text(b"alpha//a long middle field/beta/")
        .unwrap();
    let source = Value::from_ptr(source.as_ptr());
    let slash = Value::from_small_string("/").unwrap();
    let small = Value::from_small_string("a//z").unwrap();
    let baseline = (state.heap.object_count(), state.heap.allocated());
    let mut stale = None;
    for i in 0..129 {
        let input = if i % 2 == 0 { small } else { source };
        let list = text_storage::split_checked(&mut state, input, slash).unwrap();
        let buffer = split_backing(&state, list);
        if let Some(ticket) = stale {
            assert!(state.heap.thin_ref(ticket).is_err());
        }
        let words = state.list_elements(list).unwrap();
        let expected: &[&str] = if i % 2 == 0 {
            &["a", "", "z"]
        } else {
            &["alpha", "", "a long middle field", "beta", ""]
        };
        assert_eq!(words.len(), expected.len());
        for (&word, &text) in words.iter().zip(expected) {
            assert_eq!(state.read_text(word).as_deref(), Some(text));
        }
        let ticket = state
            .heap
            .project_object_field(list.as_ptr::<u8>().addr(), 0, Capabilities::READ_ONLY)
            .unwrap();
        state.config.typed_copy_limits.max_work = words.len() + 1;
        let frees = state.heap.stats().total_frees;
        for denied in [
            validate_typed_drop(&state, list, &plan),
            execute_typed_drop(&mut state, list, &plan),
        ] {
            assert!(
                matches!(denied, Err(InterpreterError::InvalidOperand { message })
                if message.contains("runtime work budget"))
            );
        }
        assert_eq!(state.heap.stats().total_frees, frees);
        assert!(state.heap.thin_ref(ticket).is_ok());
        assert_eq!(split_backing(&state, list), buffer);
        state.config.typed_copy_limits.max_work += 1;
        validate_typed_drop(&state, list, &plan).unwrap();
        execute_typed_drop(&mut state, list, &plan).unwrap();
        assert!(state.heap.thin_ref(ticket).is_err());
        stale = Some(ticket);
        assert!(!state.heap.contains(list.as_ptr()));
        assert!(!state.heap.contains(buffer.as_ptr()));
        assert!(state.heap.contains(source.as_ptr()));
        assert_eq!(
            (state.heap.object_count(), state.heap.allocated()),
            baseline
        );
    }
}

#[test]
fn split_typed_drop_rejects_substituted_backing_and_false_owner() {
    use super::super::text_storage;

    let mut state = InterpreterState::new(Arc::new(VbcModule::new("split_owner".into())));
    let plan = split_text_plan(&state);
    let slash = Value::from_small_string("/").unwrap();
    let owner = text_storage::split_checked(
        &mut state,
        Value::from_small_string("a/b/c").unwrap(),
        slash,
    )
    .unwrap();
    let buffer = split_backing(&state, owner);
    let expected = state.list_elements(owner).unwrap();
    assert!(expected.iter().all(|word| word.is_small_string()));

    // First copy only the three descriptor words. Then substitute the
    // backing on a second real split with the same length and capacity.
    // Neither can acquire authority over the first allocation.
    let fake = state.heap.alloc_array(TypeId::LIST, 3).unwrap();
    let fake = Value::from_ptr(fake.as_ptr());
    let original = split_list_fields(&state, owner);
    let copy = split_list_fields(&state, fake);
    // SAFETY: disjoint three-word allocations, all source words initialized.
    unsafe { original.copy_to_nonoverlapping(copy, 3) };
    let other = text_storage::split_checked(
        &mut state,
        Value::from_small_string("x/y/z").unwrap(),
        slash,
    )
    .unwrap();
    assert_ne!(split_backing(&state, other), buffer);
    let fields = split_list_fields(&state, other);
    // SAFETY: the sole descriptor has three words. Both backing arrays
    // contain three live inline values, so no owning element is shared.
    unsafe { fields.add(2).write_unaligned(buffer) };
    for claimant in [fake, other] {
        validate_typed_drop(&state, claimant, &plan).unwrap();
        execute_typed_drop(&mut state, claimant, &plan).unwrap();
        assert!(!state.heap.contains(claimant.as_ptr()));
        assert!(state.heap.contains(owner.as_ptr()));
        assert_eq!(split_backing(&state, owner), buffer);
        assert_eq!(state.list_elements(owner).unwrap(), expected);
    }
    validate_typed_drop(&state, owner, &plan).unwrap();
    execute_typed_drop(&mut state, owner, &plan).unwrap();
    assert!(!state.heap.contains(buffer.as_ptr()));
    assert!(!state.heap.contains(owner.as_ptr()));
}

#[test]
fn split_buffer_remains_private_across_disjoint_writes() {
    use super::super::{
        ffi_extended::{cbgr_user_allocate, cbgr_user_deallocate},
        text_storage,
    };
    use crate::{
        Reg,
        bytecode::{encode_instruction, encode_type_ref},
        instruction::{Instruction as I, MemSubOpcode},
        interpreter::Interpreter,
        module::{FunctionDescriptor, FunctionId},
        types::{FieldDescriptor, TypeDescriptor, TypeKind},
    };

    let mut module = VbcModule::new("split_transfer".into());
    let ty = TypeId(TypeId::FIRST_USER);
    let mut pair = TypeDescriptor {
        id: ty,
        name: module.intern_string("Pair"),
        kind: TypeKind::Record,
        size: 16,
        alignment: 8,
        ..Default::default()
    };
    for (offset, name) in [(0, "left"), (8, "right")] {
        pair.fields.push(FieldDescriptor {
            name: module.intern_string(name),
            offset,
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    module.types.push(pair);

    let mut f = FunctionDescriptor::new(module.intern_string("transfer"));
    f.id = FunctionId(0);
    f.register_count = 6;
    let mut operands = vec![0, 1];
    encode_type_ref(&TypeRef::Concrete(ty), &mut operands);
    encode_instruction(
        &I::MemExtended {
            sub_op: MemSubOpcode::PtrWriteRecord as u8,
            operands,
        },
        &mut module.bytecode,
    );
    encode_instruction(
        &I::RefLocal {
            dst: Reg(4),
            src: Reg(2),
        },
        &mut module.bytecode,
    );
    encode_instruction(
        &I::MemExtended {
            sub_op: MemSubOpcode::Replace as u8,
            operands: vec![5, 4, 3],
        },
        &mut module.bytecode,
    );
    encode_instruction(&I::Ret { value: Reg(5) }, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32;
    module.functions.push(f);
    let mut vm = Interpreter::new(module.into());
    let plan = split_text_plan(&vm.state);
    let slots = cbgr_user_allocate(&mut vm.state, 32, 8);
    assert_ne!(slots, 0);
    let managed = vm.state.heap.alloc(ty, 16).unwrap();
    let mut foreign = [Value::unit(); 2];
    let address = foreign.as_mut_ptr() as usize;
    vm.state.cbgr_bridge_extents.insert(address, 16);

    // Same VM, direct and interior writes. A generic barrier before a
    // separate transfer must remain a barrier. A managed write stays opaque.
    for (address, barrier, released) in [
        (slots, false, true),
        (slots + 16, false, true),
        (slots, true, false),
        (managed.data_ptr() as i64, false, false),
        (address as i64, false, false),
        (slots + 16, false, true),
    ] {
        let owner = text_storage::split_checked(
            &mut vm.state,
            Value::from_small_string("a/b").unwrap(),
            Value::from_small_string("/").unwrap(),
        )
        .unwrap();
        let buffer = split_backing(&vm.state, owner);
        if barrier {
            vm.state.heap.advance_epoch();
        }
        let epoch = vm.state.heap.epoch();
        let record = vm
            .state
            .heap
            .alloc_with_init(ty, 16, |data| {
                data[..8].copy_from_slice(&Value::from_i64(42).to_bits().to_ne_bytes());
                data[8..].copy_from_slice(&Value::from_i64(13).to_bits().to_ne_bytes());
            })
            .unwrap();
        let old = Value::from_small_string("old").unwrap();
        let replaced = vm
            .execute_function_with_args(
                FunctionId(0),
                &[
                    Value::from_i64(address),
                    Value::from_ptr(record.as_ptr()),
                    old,
                    Value::from_small_string("new").unwrap(),
                ],
            )
            .unwrap();
        assert_eq!(replaced, old);
        assert_eq!(vm.state.heap.epoch(), epoch + 2);
        assert!(!vm.state.heap.contains(record.as_ptr()));
        // SAFETY: all destinations are live, aligned allocations of at
        // least two words, and the transfer just initialized both words.
        let transferred = unsafe { (address as *const [Value; 2]).read() };
        assert_eq!(transferred.map(|v| v.try_as_i64()), [Some(42), Some(13)]);
        validate_typed_drop(&vm.state, owner, &plan).unwrap();
        execute_typed_drop(&mut vm.state, owner, &plan).unwrap();
        assert!(!vm.state.heap.contains(owner.as_ptr()));
        assert_eq!(!vm.state.heap.contains(buffer.as_ptr()), released);
    }
    vm.state.cbgr_bridge_extents.remove(&address);
    cbgr_user_deallocate(&mut vm.state, slots);
}

#[test]
fn split_buffer_retirement_requires_unexported_addresses_and_the_issuing_epoch() {
    use super::super::text_storage;
    use crate::interpreter::heap::ProjectionEncoding;
    use crate::value::Capabilities;

    for export in [false, true] {
        let mut state = InterpreterState::new(Arc::new(VbcModule::new("split_epoch".into())));
        let plan = split_text_plan(&state);
        let owner = text_storage::split_checked(
            &mut state,
            Value::from_small_string("a/b").unwrap(),
            Value::from_small_string("/").unwrap(),
        ).unwrap();
        let buffer = split_backing(&state, owner);
        let data = state.heap.backing_view(buffer.as_ptr()).data;
        if export {
            let view = state.heap.project_sequence(
                owner.as_ptr::<u8>().addr(), 2, buffer, data, None, 2,
                ProjectionEncoding::Value, Capabilities::READ_ONLY,
            ).unwrap();
            let item = state.heap.project_sequence_element(view, 0, Capabilities::READ_ONLY).unwrap();
            let _export = state.heap.thin_ref(item).unwrap();
            state.heap.revoke_projections(owner.as_ptr::<u8>().addr());
        } else {
            state.heap.advance_epoch();
        }
        validate_typed_drop(&state, owner, &plan).unwrap();
        execute_typed_drop(&mut state, owner, &plan).unwrap();
        assert!(!state.heap.contains(owner.as_ptr()));
        assert!(state.heap.contains(buffer.as_ptr()));
    }
}
