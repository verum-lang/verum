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
