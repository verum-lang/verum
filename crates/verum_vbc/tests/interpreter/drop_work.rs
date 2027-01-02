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
fn a_list_witness_error_only_applies_to_a_list_carrier() {
    use super::super::list_storage::OwnedElements;
    use verum_common::well_known_types::WellKnownType;
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("carrier".into())));
    let plan = CleanupPlan::Record {
        owner: TypeId(TypeId::FIRST_USER),
        standard_record: Some(WellKnownType::List),
        owner_args: Default::default(),
        fields: Default::default(),
    };
    let record = state.heap.alloc(TypeId(TypeId::FIRST_USER), 8).unwrap();
    let list = state.heap.alloc(TypeId::LIST, 24).unwrap();
    let source = Value::from_ptr(record.as_ptr());
    let native = Value::from_ptr(list.as_ptr());
    assert!(OwnedElements::resolve(&state, source, &plan).unwrap().is_none());
    assert!(matches!(
        OwnedElements::resolve(&state, native, &plan),
        Err(InterpreterError::Panic { message }) if message.contains("declared element witness")
    ));
    assert!(state.heap.contains(record.as_ptr()));
    assert!(state.heap.contains(list.as_ptr()));
}

#[test]
fn map_bucket_plan_keeps_exact_fuel_and_order_without_inert_queue_items() {
    use super::BucketDrop;
    use CleanupPlan::{Ignore, Text};
    fn check<const REVERSE: bool>(pair: [CleanupPlan; 2], expected: &[i64]) {
        let plan = BucketDrop::prepare(pair);
        let mut work = DropStack::new();
        let words = [Value::from_i64(11), Value::from_i64(22)];
        let mut short = 1;
        assert!(matches!(
            plan.queue::<REVERSE>(&mut work, &mut short, words),
            Err(InterpreterError::InvalidOperand { .. })
        ));
        assert_eq!(short, 1);
        assert!(work.is_empty());
        let mut budget = 48;
        for _ in 0..24 {
            plan.queue::<REVERSE>(&mut work, &mut budget, words).unwrap();
        }
        assert_eq!(budget, 0);
        assert_eq!(work.len(), 24 * expected.len());
        if expected.is_empty() {
            assert!(!work.spilled());
        }
        for &word in expected.iter().cycle().take(work.len()) {
            let Some(DropWork::Value(value, action)) = work.pop() else {
                panic!("expected a scheduled bucket slot")
            };
            assert!(matches!(action.plan(), CleanupPlan::Text));
            assert_eq!(value.try_as_i64(), Some(word));
        }
        assert!(work.is_empty());
    }
    check::<false>([Ignore, Ignore], &[]);
    check::<false>([Ignore, Text], &[22]);
    check::<false>([Text, Ignore], &[11]);
    check::<true>([Ignore, Text], &[22]);
    check::<true>([Text, Ignore], &[11]);
    check::<false>([Text, Text], &[22, 11]);
    check::<true>([Text, Text], &[11, 22]);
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
    let refused = list_storage::take_owned_elements(&mut state, value, &plan, budget, |gen_id, list| {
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
        let refused = list_storage::take_owned_elements(&mut state, list, &plan, budget, |generation, words| {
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

fn build_canonical_list_drop_module(
    drop_name: &str,
    resize_cap: i8,
    extra_call: bool,
    break_zero_flow: bool,
) -> (VbcModule, TypeId) {
    use crate::{
        bytecode::encode_instruction,
        instruction::{Instruction as I, MemSubOpcode, Reg, RegRange, TypeInspection},
        module::{FunctionDescriptor, FunctionId, ParamDescriptor},
        types::{FieldDescriptor, TypeDescriptor, TypeKind, TypeParamDescriptor, TypeParamId},
    };

    let mut module = VbcModule::new("core.collections.list".into());
    let list_id = TypeId::LIST;
    let origin = module.intern_string("core.collections.list");
    let drop_fn_id = FunctionId(0);

    let mut list_desc = TypeDescriptor {
        id: list_id,
        name: module.intern_string("List"),
        origin_module: Some(origin),
        kind: TypeKind::Record,
        size: 24,
        alignment: 8,
        drop_fn: Some(drop_fn_id.0),
        ..Default::default()
    };
    list_desc.type_params.push(TypeParamDescriptor {
        id: TypeParamId(0),
        name: module.intern_string("T"),
        ..Default::default()
    });
    for (offset, name, ty) in [
        (0, "len", TypeRef::Concrete(TypeId::INT)),
        (8, "cap", TypeRef::Concrete(TypeId::INT)),
        (16, "data", TypeRef::Concrete(TypeId::PTR)),
    ] {
        list_desc.fields.push(FieldDescriptor {
            name: module.intern_string(name),
            offset,
            type_ref: ty,
            ..Default::default()
        });
    }
    module.types.push(list_desc);

    let mut drop_fn = FunctionDescriptor::new(module.intern_string(drop_name));
    drop_fn.id = drop_fn_id;
    drop_fn.register_count = 8;
    drop_fn.type_params.push(TypeParamDescriptor {
        id: TypeParamId(0),
        name: module.intern_string("T"),
        ..Default::default()
    });
    let self_ref_ty = TypeRef::Reference {
        inner: Box::new(TypeRef::Instantiated {
            base: list_id,
            args: vec![TypeRef::Generic(TypeParamId(0))],
        }),
        mutability: crate::types::Mutability::Mutable,
        tier: crate::types::CbgrTier::Tier0,
    };
    drop_fn.params.push(ParamDescriptor {
        name: module.intern_string("self"),
        type_ref: self_ref_ty.clone(),
        is_mut: true,
        default: None,
        type_name: crate::types::StringId::EMPTY,
    });
    drop_fn.semantic_params = Some([Some(self_ref_ty)].into_iter().collect());

    // Build a real executable canonical List.drop body:
    //   r1 = needs_drop(T)
    //   if !r1 -> skip_loop (set len = 0)
    //   loop: r2 = self.len; if r2 <= 0 -> done; r3 = r2 - 1; r4 = list_storage_read(self, r3);
    //         self.len = r3; drop_typed<T>(r4); jmp loop
    //   done: r5 = resize_cap; [optional branch merge breaking zero flow]; list_storage_resize(self, r5); retv
    let mut code = Vec::new();
    let emit = |instr: &I, buf: &mut Vec<u8>| encode_instruction(instr, buf);

    emit(
        &I::TypeInspect {
            dst: Reg(1),
            type_ref: TypeRef::Generic(TypeParamId(0)),
            query: TypeInspection::NeedsDrop,
        },
        &mut code,
    );
    if extra_call {
        emit(
            &I::Call {
                dst: Reg(7),
                func_id: 1,
                args: RegRange {
                    start: Reg(7),
                    count: 0,
                },
            },
            &mut code,
        );
    }
    // Check r1 == 0 -> jump to clear_len (compute jump offset after emitting loop)
    let mut loop_body = Vec::new();
    emit(
        &I::GetF {
            dst: Reg(2),
            obj: Reg(0),
            field_idx: 0,
        },
        &mut loop_body,
    );
    emit(&I::LoadI { dst: Reg(3), value: 0 }, &mut loop_body);
    emit(
        &I::CmpI {
            op: crate::instruction::CompareOp::Gt,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(3),
        },
        &mut loop_body,
    );
    let mut iter_tail = Vec::new();
    emit(&I::LoadI { dst: Reg(3), value: 1 }, &mut iter_tail);
    emit(
        &I::BinaryI {
            op: crate::instruction::BinaryIntOp::Sub,
            dst: Reg(3),
            a: Reg(2),
            b: Reg(3),
        },
        &mut iter_tail,
    );
    emit(
        &I::MemExtended {
            sub_op: MemSubOpcode::ListStorageRead as u8,
            operands: vec![4, 0, 3],
        },
        &mut iter_tail,
    );
    emit(
        &I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(3),
        },
        &mut iter_tail,
    );
    emit(
        &I::DropTyped {
            src: Reg(4),
            type_ref: TypeRef::Generic(TypeParamId(0)),
        },
        &mut iter_tail,
    );
    // Measure exact varint-encoded branch sizes for back_jmp and jmp_not_exit.
    let mut jmp_not_exit = Vec::new();
    let mut back_jmp = Vec::new();
    let mut jmp_not_len = 3usize;
    for _ in 0..4 {
        let mut b_len = 2usize;
        for _ in 0..4 {
            back_jmp.clear();
            let dist = -(loop_body.len() as i32 + jmp_not_len as i32 + iter_tail.len() as i32 + b_len as i32);
            emit(&I::Jmp { offset: dist }, &mut back_jmp);
            if back_jmp.len() == b_len {
                break;
            }
            b_len = back_jmp.len();
        }
        jmp_not_exit.clear();
        emit(
            &I::JmpNot {
                cond: Reg(4),
                offset: (iter_tail.len() + back_jmp.len()) as i32,
            },
            &mut jmp_not_exit,
        );
        if jmp_not_exit.len() == jmp_not_len {
            break;
        }
        jmp_not_len = jmp_not_exit.len();
    }
    loop_body.extend_from_slice(&jmp_not_exit);
    loop_body.extend_from_slice(&iter_tail);
    loop_body.extend_from_slice(&back_jmp);

    let mut clear_len = Vec::new();
    emit(&I::LoadI { dst: Reg(5), value: 0 }, &mut clear_len);
    emit(
        &I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(5),
        },
        &mut clear_len,
    );
    let mut skip_clear = Vec::new();
    emit(
        &I::Jmp {
            offset: clear_len.len() as i32,
        },
        &mut skip_clear,
    );

    emit(
        &I::JmpNot {
            cond: Reg(1),
            offset: (loop_body.len() + skip_clear.len()) as i32,
        },
        &mut code,
    );
    code.extend_from_slice(&loop_body);
    code.extend_from_slice(&skip_clear);
    code.extend_from_slice(&clear_len);

    emit(
        &I::LoadI {
            dst: Reg(5),
            value: i64::from(resize_cap),
        },
        &mut code,
    );
    if break_zero_flow {
        // Jump target immediately before ListStorageResize conservatively clears `known_zero`.
        emit(&I::Jmp { offset: 0 }, &mut code);
    }
    emit(
        &I::MemExtended {
            sub_op: MemSubOpcode::ListStorageResize as u8,
            operands: vec![6, 0, 5],
        },
        &mut code,
    );
    emit(&I::RetV, &mut code);

    drop_fn.bytecode_offset = 0;
    drop_fn.bytecode_length = code.len() as u32;
    module.bytecode = code;
    module.functions.push(drop_fn);
    (module, list_id)
}

#[test]
fn canonical_list_drop_fast_path_retires_text_and_int_lists_without_leaks() {
    use super::super::text_storage;
    use crate::drop_plan::CanonicalListCleanup;

    let (module, list_id) =
        build_canonical_list_drop_module("core.collections.list.List.drop", 0, false, false);
    let text_list_ty = TypeRef::Instantiated {
        base: list_id,
        args: vec![TypeRef::Concrete(TypeId::TEXT)],
    };
    let int_list_ty = TypeRef::Instantiated {
        base: list_id,
        args: vec![TypeRef::Concrete(TypeId::INT)],
    };

    let text_plan = crate::drop_plan::build(&module, &text_list_ty).unwrap();
    assert!(matches!(
        &text_plan,
        CleanupPlan::Glue {
            canonical_list_cleanup: Some(CanonicalListCleanup::Text),
            ..
        }
    ));
    let int_plan = crate::drop_plan::build(&module, &int_list_ty).unwrap();
    assert!(matches!(
        &int_plan,
        CleanupPlan::Glue {
            canonical_list_cleanup: Some(CanonicalListCleanup::Ignore),
            ..
        }
    ));

    let mut state = InterpreterState::new(Arc::new(module));
    let base_objects = state.heap.object_count();
    let base_bytes = state.heap.allocated();

    // 20 repeated calls without VM reset: zero leaks, zero Glue instructions executed.
    for _ in 0..20 {
        let src = state
            .heap
            .alloc_text(b"alpha long segment/beta long segment/gamma long segment/short")
            .unwrap();
        let src_val = Value::from_ptr(src.as_ptr());
        let split_list = text_storage::split_checked(
            &mut state,
            src_val,
            Value::from_small_string("/").unwrap(),
        )
        .unwrap();
        let buffer = split_backing(&state, split_list);

        let instrs_before = state.global_instruction_count;
        validate_typed_drop(&state, split_list, &text_plan).unwrap();
        execute_typed_drop(&mut state, split_list, &text_plan).unwrap();
        assert_eq!(
            state.global_instruction_count, instrs_before,
            "canonical List<Text> fast drop must not execute Tier-0 List.drop bytecode"
        );
        assert!(!state.heap.contains(split_list.as_ptr()));
        assert!(!state.heap.contains(buffer.as_ptr()));

        // Destroy the source Text too so heap returns strictly to baseline.
        execute_typed_drop(&mut state, src_val, &CleanupPlan::Text).unwrap();
        assert_eq!(state.heap.object_count(), base_objects);
        assert_eq!(state.heap.allocated(), base_bytes);
    }

    // Empty List<Int> (null backing) retires cleanly without leaks.
    let empty = state.heap.alloc_array(TypeId::LIST, 3).unwrap();
    unsafe {
        let fields = empty.data_ptr().cast::<Value>();
        fields.write_unaligned(Value::from_i64(0));
        fields.add(1).write_unaligned(Value::from_i64(0));
        fields
            .add(2)
            .write_unaligned(Value::from_ptr(std::ptr::null_mut::<()>()));
    }
    let empty_val = Value::from_ptr(empty.as_ptr());
    validate_typed_drop(&state, empty_val, &int_plan).unwrap();
    execute_typed_drop(&mut state, empty_val, &int_plan).unwrap();
    assert!(!state.heap.contains(empty_val.as_ptr()));
    assert_eq!(state.heap.object_count(), base_objects);
    assert_eq!(state.heap.allocated(), base_bytes);

    // Atomic refusal on a corrupted Text element before detaching or freeing anything.
    let src = state
        .heap
        .alloc_text(b"first long text/second long text")
        .unwrap();
    let split_list = text_storage::split_checked(
        &mut state,
        Value::from_ptr(src.as_ptr()),
        Value::from_small_string("/").unwrap(),
    )
    .unwrap();
    let buffer = split_backing(&state, split_list);
    // Overwrite element 1 with an invalid non-Text integer word.
    unsafe {
        let data = state.heap.backing_view(buffer.as_ptr()).data.cast::<Value>();
        data.add(1).write_unaligned(Value::from_i64(12345));
    }
    let frees_before = state.heap.stats().total_frees;
    assert!(validate_typed_drop(&state, split_list, &text_plan).is_err());
    assert!(state.heap.contains(split_list.as_ptr()));
    assert!(state.heap.contains(buffer.as_ptr()));
    assert_eq!(state.heap.stats().total_frees, frees_before);
}

#[test]
fn canonical_list_drop_fast_path_rejects_custom_nonzero_or_metered_drops() {
    use super::super::text_storage;
    use crate::drop_plan::CanonicalListCleanup;
    use std::sync::atomic::AtomicBool;

    // Negative control A: renamed destructor is never treated as canonical.
    let (renamed, list_id) =
        build_canonical_list_drop_module("user.List.drop", 0, false, false);
    let ty = TypeRef::Instantiated {
        base: list_id,
        args: vec![TypeRef::Concrete(TypeId::TEXT)],
    };
    assert!(matches!(
        crate::drop_plan::build(&renamed, &ty).unwrap(),
        CleanupPlan::Glue {
            canonical_list_cleanup: None,
            ..
        }
    ));

    // Negative control B: destructor with an extra guest Call is rejected.
    let (with_call, _) =
        build_canonical_list_drop_module("core.collections.list.List.drop", 0, true, false);
    assert!(matches!(
        crate::drop_plan::build(&with_call, &ty).unwrap(),
        CleanupPlan::Glue {
            canonical_list_cleanup: None,
            ..
        }
    ));

    // Negative control C: non-zero ListStorageResize capacity is rejected.
    let (nonzero, _) =
        build_canonical_list_drop_module("core.collections.list.List.drop", 1, false, false);
    assert!(matches!(
        crate::drop_plan::build(&nonzero, &ty).unwrap(),
        CleanupPlan::Glue {
            canonical_list_cleanup: None,
            ..
        }
    ));

    // Negative control D: branch merge clearing `known_zero` before resize is rejected.
    let (merged, _) =
        build_canonical_list_drop_module("core.collections.list.List.drop", 0, false, true);
    assert!(matches!(
        crate::drop_plan::build(&merged, &ty).unwrap(),
        CleanupPlan::Glue {
            canonical_list_cleanup: None,
            ..
        }
    ));

    // Negative control E: metered / traced / cancellable / tight-budget execution falls back to Glue.
    let (canonical, _) =
        build_canonical_list_drop_module("core.collections.list.List.drop", 0, false, false);
    let plan = crate::drop_plan::build(&canonical, &ty).unwrap();
    assert!(matches!(
        &plan,
        CleanupPlan::Glue {
            canonical_list_cleanup: Some(CanonicalListCleanup::Text),
            ..
        }
    ));
    let module = Arc::new(canonical);

    for mode in 0..4 {
        let mut state = InterpreterState::new(Arc::clone(&module));
        match mode {
            0 => state.config.count_instructions = true,
            1 => state.config.max_instructions = 120,
            2 => state.config.cancel_flag = Some(Arc::new(AtomicBool::new(false))),
            // Tiny max_work (2) cannot fit 4 elements + 1, so fast path declines
            // and ordinary Glue executes cleanly without a false budget error.
            _ => state.config.typed_copy_limits.max_work = 2,
        }
        let src = state
            .heap
            .alloc_text(b"one long item/two long item/three long item/four long item")
            .unwrap();
        let split_list = text_storage::split_checked(
            &mut state,
            Value::from_ptr(src.as_ptr()),
            Value::from_small_string("/").unwrap(),
        )
        .unwrap();
        let buffer = split_backing(&state, split_list);

        validate_typed_drop(&state, split_list, &plan).unwrap();
        execute_typed_drop(&mut state, split_list, &plan).unwrap();
        assert!(!state.heap.contains(split_list.as_ptr()));
        assert!(
            !state.heap.contains(buffer.as_ptr()),
            "PendingBuffer::finish must still free private backing on Glue fallback (mode {mode})"
        );
        if mode == 0 || mode == 1 {
            assert!(
                state.global_instruction_count > 0,
                "mode {mode} must execute Tier-0 List.drop instructions"
            );
        }
    }
}

#[test]
fn flat_sum_drop_fast_path_retires_scalar_sums_and_preserves_negative_controls() {
    use super::super::flat_drop::{Prepared, flat_work};
    use crate::{
        Reg,
        types::{FieldDescriptor, TypeDescriptor, TypeKind, VariantDescriptor, VariantKind},
    };

    let mut module = VbcModule::new("flat_sum_drop".into());
    let maybe_id = TypeId(TypeId::FIRST_USER);
    let mut maybe_desc = TypeDescriptor {
        id: maybe_id,
        name: module.intern_string("MaybeInt"),
        kind: TypeKind::Sum,
        size: 16,
        alignment: 8,
        ..Default::default()
    };
    maybe_desc.variants.push(VariantDescriptor {
        name: module.intern_string("None"),
        tag: 0,
        kind: VariantKind::Unit,
        arity: 0,
        fields: Default::default(),
        ..Default::default()
    });
    let some_fields = smallvec::smallvec![FieldDescriptor {
        name: module.intern_string("0"),
        offset: 8,
        type_ref: TypeRef::Concrete(TypeId::INT),
        declaration_type: Some(TypeRef::Concrete(TypeId::INT)),
        ..Default::default()
    }];
    maybe_desc.variants.push(VariantDescriptor {
        name: module.intern_string("Some"),
        tag: 1,
        kind: VariantKind::Tuple,
        arity: 1,
        fields: some_fields,
        ..Default::default()
    });
    module.types.push(maybe_desc);

    let owned_sum_id = TypeId(TypeId::FIRST_USER + 1);
    let mut owned_sum = TypeDescriptor {
        id: owned_sum_id,
        name: module.intern_string("MaybeText"),
        kind: TypeKind::Sum,
        size: 16,
        alignment: 8,
        ..Default::default()
    };
    let text_fields = smallvec::smallvec![FieldDescriptor {
        name: module.intern_string("0"),
        offset: 8,
        type_ref: TypeRef::Concrete(TypeId::TEXT),
        declaration_type: Some(TypeRef::Concrete(TypeId::TEXT)),
        ..Default::default()
    }];
    owned_sum.variants.push(VariantDescriptor {
        name: module.intern_string("Some"),
        tag: 0,
        kind: VariantKind::Tuple,
        arity: 1,
        fields: text_fields,
        ..Default::default()
    });
    module.types.push(owned_sum);

    let ty = TypeRef::Concrete(maybe_id);
    let plan = crate::drop_plan::build(&module, &ty).unwrap();
    assert_eq!(flat_work(&module, &ty, &plan), Some(3));

    // Negative control: sum with a non-Ignore (Text) field MUST NOT be flat.
    let owned_ty = TypeRef::Concrete(owned_sum_id);
    let owned_plan = crate::drop_plan::build(&module, &owned_ty).unwrap();
    assert_eq!(flat_work(&module, &owned_ty, &owned_plan), None);

    let prepared = Prepared {
        ty: ty.clone(),
        plan: plan.clone(),
        flat: flat_work(&module, &ty, &plan),
    };
    let mut state = InterpreterState::new(Arc::new(module));
    let _ = state.call_stack.push_frame(crate::module::FunctionId(0), 4, 0, Reg(0));
    state.registers.push_frame(4);
    let baseline = (state.heap.object_count(), state.heap.allocated());

    // Repeated flat drops across 256 None/Some values must leak zero memory
    // and bump slot generation every time.
    for i in 0..256 {
        let (tag, count) = if i % 2 == 0 { (0u32, 0u32) } else { (1u32, 1u32) };
        let obj = state.heap.alloc_variant(maybe_id, tag, count).unwrap();
        if count == 1 {
            unsafe {
                obj.data_ptr()
                    .add(8)
                    .cast::<Value>()
                    .write_unaligned(Value::from_i64(i as i64));
            }
        }
        let val = Value::from_ptr(obj.as_ptr());
        let slot = state.registers.physical_slot(state.reg_base());
        let gen_before = state.registers.get_generation(slot);
        state.set_reg(Reg(0), val);
        super::apply_typed_drop(&mut state, Reg(0), &prepared).unwrap();
        assert!(state.get_reg(Reg(0)).is_unit());
        assert_ne!(state.registers.get_generation(slot), gen_before);
        assert!(!state.heap.contains(val.as_ptr()));
    }
    assert_eq!((state.heap.object_count(), state.heap.allocated()), baseline);

    // Negative control: tight work budget (max_work = 2) falls back to exact
    // per-variant validation — None (needs 2) passes, Some (needs 3) fails.
    state.config.typed_copy_limits.max_work = 2;
    let none_obj = state.heap.alloc_variant(maybe_id, 0, 0).unwrap();
    let none_val = Value::from_ptr(none_obj.as_ptr());
    state.set_reg(Reg(0), none_val);
    super::apply_typed_drop(&mut state, Reg(0), &prepared).unwrap();
    assert!(!state.heap.contains(none_val.as_ptr()));

    let some_obj = state.heap.alloc_variant(maybe_id, 1, 1).unwrap();
    let some_val = Value::from_ptr(some_obj.as_ptr());
    state.set_reg(Reg(0), some_val);
    assert!(matches!(
        super::apply_typed_drop(&mut state, Reg(0), &prepared),
        Err(InterpreterError::InvalidOperand { message })
            if message.contains("runtime work budget")
    ));
    assert!(state.heap.contains(some_val.as_ptr()));

    // Restore normal budget and verify bad tag / wrong extent / non-pointer refusals.
    state.config.typed_copy_limits.max_work = 1000;
    super::apply_typed_drop(&mut state, Reg(0), &prepared).unwrap();

    for (tag, count, expected_err) in [
        (7u32, 0u32, "sum tag is not declared"),
        (1u32, 0u32, "payload extent does not match"),
        (0u32, 1u32, "payload extent does not match"),
    ] {
        let bad = state.heap.alloc_variant(maybe_id, tag, count).unwrap();
        let bad_val = Value::from_ptr(bad.as_ptr());
        let frees_before = state.heap.stats().total_frees;
        state.set_reg(Reg(0), bad_val);
        assert!(matches!(
            super::apply_typed_drop(&mut state, Reg(0), &prepared),
            Err(InterpreterError::Panic { message }) if message.contains(expected_err)
        ));
        assert!(state.heap.contains(bad_val.as_ptr()));
        assert_eq!(state.heap.stats().total_frees, frees_before);
    }

    state.set_reg(Reg(0), Value::from_i64(99));
    assert!(matches!(
        super::apply_typed_drop(&mut state, Reg(0), &prepared),
        Err(InterpreterError::Panic { message }) if message.contains("not an owned object")
    ));
}

#[test]
fn single_pass_canonical_list_text_root_drop_preserves_atomicity_and_literals() {
    use super::super::{flat_drop::Prepared, text_storage};
    use crate::Reg;
    use crate::value::Capabilities;

    let (canonical, list_id) =
        build_canonical_list_drop_module("core.collections.list.List.drop", 0, false, false);
    let ty = TypeRef::Instantiated {
        base: list_id,
        args: vec![TypeRef::Concrete(TypeId::TEXT)],
    };
    let plan = crate::drop_plan::build(&canonical, &ty).unwrap();
    let prepared = Prepared {
        ty,
        plan,
        flat: None,
    };

    let mut state = InterpreterState::new(Arc::new(canonical));
    let _ = state.call_stack.push_frame(crate::module::FunctionId(0), 4, 0, Reg(0));
    state.registers.push_frame(4);

    let src = state
        .heap
        .alloc_text(b"first segment/xy/second longer segment/z/third longer segment")
        .unwrap();
    let lit = state.heap.alloc_text(b"shared module literal text").unwrap();
    unsafe {
        (*lit.as_ptr())
            .flags
            .insert(crate::interpreter::heap::ObjectFlags::MODULE_LITERAL);
    }
    let lit_val = Value::from_ptr(lit.as_ptr());
    let baseline = (state.heap.object_count(), state.heap.allocated());

    // 1. Positive: repeated single-pass drops (including duplicate MODULE_LITERAL
    //    entries and active CBGR projections) leak zero memory and revoke tickets.
    for iter in 0..32 {
        let split_list = text_storage::split_checked(
            &mut state,
            Value::from_ptr(src.as_ptr()),
            Value::from_small_string("/").unwrap(),
        )
        .unwrap();
        let buffer = split_backing(&state, split_list);
        if iter % 2 == 1 {
            // Replace the two SmallString slots (indices 1 and 3) with the SAME
            // immutable MODULE_LITERAL — repeated literal entries MUST succeed
            // without freeing the literal!
            unsafe {
                let data = state.heap.backing_view(buffer.as_ptr()).data.cast::<Value>();
                data.add(1).write_unaligned(lit_val);
                data.add(3).write_unaligned(lit_val);
            }
        }
        let elems = state.list_elements(split_list).unwrap();
        let ticket = state
            .heap
            .project_object_field(split_list.as_ptr::<u8>().addr(), 0, Capabilities::READ_ONLY)
            .unwrap();
        let instr_before = state.global_instruction_count;
        state.set_reg(Reg(0), split_list);
        super::apply_typed_drop(&mut state, Reg(0), &prepared).unwrap();

        assert_eq!(state.global_instruction_count, instr_before);
        assert!(state.get_reg(Reg(0)).is_unit());
        assert!(state.heap.thin_ref(ticket).is_err());
        assert!(!state.heap.contains(split_list.as_ptr()));
        assert!(!state.heap.contains(buffer.as_ptr()));
        assert!(!state.heap.contains(elems[0].as_ptr()));
        assert!(!state.heap.contains(elems[2].as_ptr()));
        assert!(!state.heap.contains(elems[4].as_ptr()));
        assert!(state.heap.contains(lit.as_ptr()));
        assert_eq!((state.heap.object_count(), state.heap.allocated()), baseline);
    }

    // 2. Negative control: corrupted mid-list element fails atomically with
    //    zero objects freed and register still holding the intact list.
    let bad_list = text_storage::split_checked(
        &mut state,
        Value::from_ptr(src.as_ptr()),
        Value::from_small_string("/").unwrap(),
    )
    .unwrap();
    let bad_buf = split_backing(&state, bad_list);
    let bad_elems = state.list_elements(bad_list).unwrap();
    unsafe {
        let data = state.heap.backing_view(bad_buf.as_ptr()).data.cast::<Value>();
        data.add(1).write_unaligned(Value::from_i64(777));
    }
    let frees_before = state.heap.stats().total_frees;
    state.set_reg(Reg(0), bad_list);
    assert!(super::apply_typed_drop(&mut state, Reg(0), &prepared).is_err());
    assert_eq!(state.heap.stats().total_frees, frees_before);
    assert_eq!(state.get_reg(Reg(0)).to_bits(), bad_list.to_bits());
    assert!(state.heap.contains(bad_list.as_ptr()));
    assert!(state.heap.contains(bad_buf.as_ptr()));
    assert!(state.heap.contains(bad_elems[0].as_ptr()));
    assert!(state.heap.contains(bad_elems[4].as_ptr()));

    // 3. Negative control: duplicate non-literal heap Text pointer inside one
    //    list MUST NOT double-free; it falls back cleanly to the general engine
    //    and reports the live-allocation refusal on the second visit.
    let dup_list = text_storage::split_checked(
        &mut state,
        Value::from_ptr(src.as_ptr()),
        Value::from_small_string("/").unwrap(),
    )
    .unwrap();
    let dup_buf = split_backing(&state, dup_list);
    let dup_elems = state.list_elements(dup_list).unwrap();
    unsafe {
        let data = state.heap.backing_view(dup_buf.as_ptr()).data.cast::<Value>();
        // Put the same heap Text (`dup_elems[0]`) in slot 1 (which was a SmallString).
        data.add(1).write_unaligned(dup_elems[0]);
    }
    state.set_reg(Reg(0), dup_list);
    assert!(matches!(
        super::apply_typed_drop(&mut state, Reg(0), &prepared),
        Err(InterpreterError::InvalidOperand { message })
            if message.contains("live record allocation")
    ));
}

#[test]
fn wave5a_array_retire_and_set_call_witness_site_cache_preserve_budgets_and_generic_isolation() {
    use crate::bytecode::encode_instructions;
    use crate::instruction::{BinaryIntOp, Instruction as I, Reg, RegRange};
    use crate::interpreter::{Interpreter, InterpreterConfig, InterpreterImage};
    use crate::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
    use crate::serialize::serialize_interpreter_cache;
    use crate::types::{FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeParamId, TypeRef, Variance};

    let arr49 = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::FLOAT)),
        length: 49,
    };
    let mut m = VbcModule::new("wave5a_sites".to_string());
    let dummy_tid = TypeId(TypeId::FIRST_USER);
    let dummy_name = m.intern_string("Dummy");
    let field_x = m.intern_string("x");
    let mut dummy_desc = TypeDescriptor {
        id: dummy_tid,
        name: dummy_name,
        kind: TypeKind::Record,
        size: 8,
        alignment: 8,
        ..Default::default()
    };
    dummy_desc.fields.push(FieldDescriptor {
        name: field_x,
        type_ref: TypeRef::Concrete(TypeId::INT),
        offset: 0,
        ..Default::default()
    });
    m.types.push(dummy_desc);

    let m_one = m.intern_string("size_one");
    let m_two = m.intern_string("size_two");
    let self_name = m.intern_string("self");
    let tp = |m: &mut VbcModule, name: &str, id: u16| TypeParamDescriptor {
        name: m.intern_string(name),
        id: TypeParamId(id),
        bounds: Default::default(),
        default: None,
        variance: Variance::Invariant,
        type_bounds: Default::default(),
    };
    let self_param = ParamDescriptor {
        name: self_name,
        type_ref: TypeRef::Concrete(dummy_tid),
        ..Default::default()
    };

    // fn 0: drops `[Float; 49]` in r0 across a loop, exercising `Action::RetireArray`.
    let f0_ops = vec![
        I::LoadSmallI { dst: Reg(1), value: 0 },
        I::LoadSmallI { dst: Reg(2), value: 3 },
        I::CmpI { op: crate::instruction::CompareOp::Lt, dst: Reg(3), a: Reg(1), b: Reg(2) },
        I::JmpNot { cond: Reg(3), offset: 5 },
        I::DropTyped { src: Reg(0), type_ref: arr49 },
        I::LoadSmallI { dst: Reg(4), value: 1 },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(1), b: Reg(4) },
        I::Jmp { offset: -5 },
        I::Ret { value: Reg(1) },
    ];
    let f0_off = m.bytecode.len() as u32;
    let f0_len = crate::bytecode::encode_instructions_with_fixup(&f0_ops, &mut m.bytecode) as u32;
    let mut f0 = FunctionDescriptor::new(m.intern_string("drop_arr49"));
    f0.id = FunctionId(0);
    f0.register_count = 5;
    f0.bytecode_offset = f0_off;
    f0.bytecode_length = f0_len;
    m.add_function(f0);

    // fn 1: `Dummy.size_one<T>(self) -> Int` returning `size_of::<T>()`.
    let f1_ops = vec![
        I::TypeLayout {
            dst: Reg(1),
            type_ref: TypeRef::Generic(TypeParamId(0)),
            property: crate::instruction::LayoutProperty::Size,
        },
        I::Ret { value: Reg(1) },
    ];
    let f1_off = m.bytecode.len() as u32;
    let f1_len = encode_instructions(&f1_ops, &mut m.bytecode) as u32;
    let mut f1 = FunctionDescriptor::new(m.intern_string("Dummy.size_one"));
    f1.id = FunctionId(1);
    f1.parent_type = Some(dummy_tid);
    f1.params.push(self_param.clone());
    f1.return_type = TypeRef::Concrete(TypeId::INT);
    f1.register_count = 2;
    f1.type_params.push(tp(&mut m, "T", 0));
    f1.bytecode_offset = f1_off;
    f1.bytecode_length = f1_len;
    m.add_function(f1);

    // fn 2: `Dummy.size_two<A, B>(self) -> Int` returning `size_of::<A>() + size_of::<B>()`.
    let f2_ops = vec![
        I::TypeLayout {
            dst: Reg(1),
            type_ref: TypeRef::Generic(TypeParamId(0)),
            property: crate::instruction::LayoutProperty::Size,
        },
        I::TypeLayout {
            dst: Reg(2),
            type_ref: TypeRef::Generic(TypeParamId(1)),
            property: crate::instruction::LayoutProperty::Size,
        },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(1), b: Reg(2) },
        I::Ret { value: Reg(1) },
    ];
    let f2_off = m.bytecode.len() as u32;
    let f2_len = encode_instructions(&f2_ops, &mut m.bytecode) as u32;
    let mut f2 = FunctionDescriptor::new(m.intern_string("Dummy.size_two"));
    f2.id = FunctionId(2);
    f2.parent_type = Some(dummy_tid);
    f2.params.push(self_param);
    f2.return_type = TypeRef::Concrete(TypeId::INT);
    f2.register_count = 3;
    f2.type_params.push(tp(&mut m, "A", 0));
    f2.type_params.push(tp(&mut m, "B", 1));
    f2.bytecode_offset = f2_off;
    f2.bytecode_length = f2_len;
    m.add_function(f2);

    // fn 3: concrete caller executing 2-arg `SetCallWitness [Text, Int]` -> `CallM(size_two)`.
    let f3_ops = vec![
        I::New { dst: Reg(0), type_id: dummy_tid.0, field_count: 1 },
        I::SetCallWitness {
            type_args: vec![TypeRef::Concrete(TypeId::TEXT), TypeRef::Concrete(TypeId::INT)],
        },
        I::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id: m_two.0,
            args: RegRange { start: Reg(0), count: 0 },
        },
        I::Ret { value: Reg(1) },
    ];
    let f3_off = m.bytecode.len() as u32;
    let f3_len = encode_instructions(&f3_ops, &mut m.bytecode) as u32;
    let mut f3 = FunctionDescriptor::new(m.intern_string("concrete_witness_two"));
    f3.id = FunctionId(3);
    f3.return_type = TypeRef::Concrete(TypeId::INT);
    f3.register_count = 2;
    f3.bytecode_offset = f3_off;
    f3.bytecode_length = f3_len;
    m.add_function(f3);

    // fn 4: generic `<T>` executing `SetCallWitness [Generic(0)]` -> `CallM(size_one)`.
    let f4_ops = vec![
        I::New { dst: Reg(0), type_id: dummy_tid.0, field_count: 1 },
        I::SetCallWitness {
            type_args: vec![TypeRef::Generic(TypeParamId(0))],
        },
        I::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id: m_one.0,
            args: RegRange { start: Reg(0), count: 0 },
        },
        I::Ret { value: Reg(1) },
    ];
    let f4_off = m.bytecode.len() as u32;
    let f4_len = encode_instructions(&f4_ops, &mut m.bytecode) as u32;
    let mut f4 = FunctionDescriptor::new(m.intern_string("generic_witness_one"));
    f4.id = FunctionId(4);
    f4.return_type = TypeRef::Concrete(TypeId::INT);
    f4.register_count = 2;
    f4.type_params.push(tp(&mut m, "T", 0));
    f4.bytecode_offset = f4_off;
    f4.bytecode_length = f4_len;
    m.add_function(f4);

    // fn 5..7: concrete callers invoking generic `f4` with distinct witnesses via `CallG`.
    let cases = [
        (TypeRef::Concrete(TypeId::BOOL), 1i64),
        (TypeRef::Concrete(TypeId::INT), 8i64),
        (TypeRef::Concrete(TypeId::TEXT), 24i64),
    ];
    for (idx, (ty_arg, _)) in cases.iter().enumerate() {
        let ops = vec![
            I::CallG {
                dst: Reg(0),
                func_id: 4,
                type_args: vec![ty_arg.clone()],
                args: RegRange { start: Reg(0), count: 0 },
            },
            I::Ret { value: Reg(0) },
        ];
        let off = m.bytecode.len() as u32;
        let len = encode_instructions(&ops, &mut m.bytecode) as u32;
        let mut fc = FunctionDescriptor::new(m.intern_string(&format!("call_generic_{idx}")));
        fc.id = FunctionId(5 + idx as u32);
        fc.return_type = TypeRef::Concrete(TypeId::INT);
        fc.register_count = 2;
        fc.bytecode_offset = off;
        fc.bytecode_length = len;
        m.add_function(fc);
    }

    let bytes = serialize_interpreter_cache(&mut m).expect("serialize VEX1");
    let mut image = InterpreterImage::decode_cache(&bytes).expect("decode VEX1");
    image.prepare_dispatch();
    let mut vm: Interpreter = image.instantiate(InterpreterConfig::default()).expect("vm");

    // 1. Repeated `[Float; 49]` drop populates `typed_sites` (`Action::RetireArray`)
    //    and succeeds across repeated calls without resetting the VM.
    for _ in 0..4 {
        let out = vm.execute_function(FunctionId(0)).expect("drop_arr49");
        assert_eq!(out, Value::from_i64(3));
    }

    // 2. Negative control: `max_work == 0` MUST reject even after `Action::RetireArray`
    //    has been linked into `typed_sites`!
    vm.state.config.typed_copy_limits.max_work = 0;
    assert!(
        vm.execute_function(FunctionId(0)).is_err(),
        "max_work == 0 must still reject cached Action::RetireArray"
    );
    vm.state.config.typed_copy_limits.max_work = 1024;

    // 3. Concrete 2-arg `SetCallWitness [Text, Int]` hits `Action::CallWitness`
    //    cache on repeat invocations and delivers `24 + 8 = 32` to `Dummy.size_two`.
    for _ in 0..4 {
        let out = vm.execute_function(FunctionId(3)).expect("concrete_witness_two");
        assert_eq!(out, Value::from_i64(32));
    }

    // 4. Negative control: generic `SetCallWitness [Generic(0)]` MUST resolve
    //    to the caller frame's active witness every time (never aliasing Bool/Int/Text).
    for (idx, (_, expected_size)) in cases.iter().enumerate() {
        let out = vm
            .execute_function(FunctionId(5 + idx as u32))
            .expect("call_generic");
        assert_eq!(
            out,
            Value::from_i64(*expected_size),
            "generic SetCallWitness must never reuse a stale concrete witness"
        );
    }
}

#[test]
fn wave5a_narrow_bitwise_handles_boxed_i64_and_preserves_i128_fallback() {
    use crate::instruction::{BitwiseOp, Instruction as I, Reg};
    use crate::interpreter::{InterpreterConfig, InterpreterImage};
    use crate::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
    use crate::serialize::serialize_interpreter_cache;
    use crate::types::{TypeId, TypeRef};

    let mut m = VbcModule::new("wave5a_bitwise".to_string());
    for (idx, op) in [
        BitwiseOp::And,
        BitwiseOp::Or,
        BitwiseOp::Xor,
        BitwiseOp::Shl,
        BitwiseOp::Shr,
        BitwiseOp::Ushr,
    ]
    .into_iter()
    .enumerate()
    {
        let ops = vec![
            I::Bitwise { op, dst: Reg(2), a: Reg(0), b: Reg(1) },
            I::Ret { value: Reg(2) },
        ];
        let off = m.bytecode.len() as u32;
        let len = crate::bytecode::encode_instructions(&ops, &mut m.bytecode) as u32;
        let mut f = FunctionDescriptor::new(m.intern_string(&format!("bw_{idx}")));
        f.id = FunctionId(idx as u32);
        for name in ["a", "b"] {
            f.params.push(ParamDescriptor {
                name: m.intern_string(name),
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.register_count = 3;
        f.bytecode_offset = off;
        f.bytecode_length = len;
        m.add_function(f);
    }

    let bytes = serialize_interpreter_cache(&mut m).expect("serialize VEX1");
    let mut image = InterpreterImage::decode_cache(&bytes).expect("decode VEX1");
    image.prepare_dispatch();
    let mut vm = image.instantiate(InterpreterConfig::default()).expect("vm");

    let a_val: i64 = -0x1234_5678_9ABC_DEF1_i64; // boxed 64-bit Int
    let b_val: i64 = i64::MAX;                   // boxed 64-bit Int (Map hash mask!)
    let a = Value::from_i64(a_val);
    let b = Value::from_i64(b_val);
    assert!(!a.is_inline_int() && !b.is_inline_int(), "must exercise boxed i64 path");

    assert_eq!(vm.execute_function_with_args(FunctionId(0), &[a, b]).unwrap().as_i64(), a_val & b_val);
    assert_eq!(vm.execute_function_with_args(FunctionId(1), &[a, b]).unwrap().as_i64(), a_val | b_val);
    assert_eq!(vm.execute_function_with_args(FunctionId(2), &[a, b]).unwrap().as_i64(), a_val ^ b_val);
    // Inline int shift that overflows 48-bit inline range into boxed i64
    let shl_out = vm
        .execute_function_with_args(FunctionId(3), &[Value::from_i64(1), Value::from_i64(50)])
        .unwrap();
    assert_eq!(shl_out.as_i64(), 1i64 << 50);
    assert_eq!(
        vm.execute_function_with_args(FunctionId(4), &[a, Value::from_i64(8)]).unwrap().as_i64(),
        a_val.wrapping_shr(8)
    );
    assert_eq!(
        vm.execute_function_with_args(FunctionId(5), &[a, Value::from_i64(8)]).unwrap().as_i64(),
        ((a_val as u64).wrapping_shr(8)) as i64
    );

    // Negative control: 128-bit operand MUST fall back cleanly to full-width i128 path.
    let big = Value::from_i128(i128::MAX);
    let mask = Value::from_i128(0x00FF_00FF_00FF_00FF_00FF_00FF_00FF_00FF_i128);
    let res128 = vm
        .execute_function_with_args(FunctionId(0), &[big, mask])
        .unwrap();
    assert!(res128.is_boxed_i128());
    assert_eq!(res128.as_i128_raw(), (i128::MAX as u128) & (0x00FF_00FF_00FF_00FF_00FF_00FF_00FF_00FF_u128));
}

